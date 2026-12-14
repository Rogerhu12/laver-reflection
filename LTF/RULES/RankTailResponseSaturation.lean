import LTF.RULES.RankTailResponseChoice
import LTF.RULES.RankTailPersistentExclusion
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.InternalHorn

/-! Simultaneous internal closure of the currently active conditional
demands of every binder. Conditions are read in one fixed persistent
prefix. Every derived head retains an actual continuation response;
nothing identifies a newly activated condition with an old true bit. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i a e q : M}

theorem responseUniform (h r seedP seedS k t : M) :
    Definable₄ (fun i a e (_ : M) => Responds h r seedP seedS k t i a e) := by
  unfold Definable₄ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 1))
    (dp_imp (nextDef (dt_var 4) (dt_var 2) (dt_var 1) (dt_var 0))
      (app₂ (eventuallyDefined h r seedP seedS k t) (dt_var 3) (dt_var 0)))

theorem responseDef {n : Nat}
    {di da de : (Fin n → M) → M}
    (first : DT di) (second : DT da) (third : DT de) :
    DP (fun ρ => Responds h r seedP seedS k t (di ρ) (da ρ) (de ρ)) :=
  app₄ (R := fun i a e (_ : M) => Responds h r seedP seedS k t i a e)
    (responseUniform h r seedP seedS k t) first second third (dt_const (num 0))

theorem parentRespondsBelow
    (marked : mark seedP (atom 4 i a) e)
    (rank : Degree (atom 4 i a) q) (within : le q r)
    (typed : Assignment.Admissible (names h) e) :
    Responds h r seedP seedS k t i a e := by
  intro value updated domain next
  let point := pair a updated
  refine ⟨S (add value point),?_⟩
  intro cut fresh large good matching
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good
  have allowed : lt value cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right value point) (lt_succ_self _)) large
  have small : lt (pair a updated) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_left value point) (lt_succ_self _)) large
  have actual : mark p (atom 4 i a) e := keep.1 _ _ marked
  obtain ⟨other,step,forced⟩ :=
    ((source (atom 4 i a) e (.inl actual)).2.2.2
      i a q rfl rank).1 actual value (.inl allowed) domain
  have same : other = updated := Choice.nextUnique step next
  subst other
  exact (table.forces (Assignment.preserves typed domain next.1) small
    (FiniteMarked.TailForces.onHigher forced within left right)).mpr trivial

end LTF.RULES.RankTail.ResponsePrefixes

namespace LTF.RULES.RankTail.ResponseSaturation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open ResponsePrefixes (Responds Family)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t rows starts closed point i a e : M}

def Start (h r seedP point : M) :=
  ∃ i a e q, point = pair (atom 4 i a) e ∧ WF a ∧
    Assignment.Admissible (names h) e ∧ mark seedP (atom 4 i a) e ∧
    Degree (atom 4 i a) q ∧ le q r

def Step (h rows k t premises target : M) :=
  (∃ i a e j b f key,
    premises = pair (pair (atom 4 i a) e) (pair (atom 4 i a) e) ∧
    target = pair (atom 4 j b) f ∧ WF a ∧ WF b ∧
    Assignment.Admissible (names h) e ∧ Assignment.Admissible (names h) f ∧
    Key.Graph (num 0) e (atom 4 i a) key ∧
    Key.Graph (num 0) f (atom 4 j b) key) ∨
  (∃ i a b e,
    premises = pair (pair (atom 4 i (atom 3 a b)) e)
      (pair (atom 4 i (atom 3 a b)) e) ∧
    target = pair (atom 4 i b) e ∧ WF a ∧ WF b ∧ Absent i a ∧
    Assignment.Admissible (names h) e ∧
    FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e ∧
    lt (pair a e) k ∧ mark t a e)

def Good (h r seedP seedS k t point : M) :=
  ∃ i a e, point = pair (atom 4 i a) e ∧ WF a ∧
    Assignment.Admissible (names h) e ∧ Responds h r seedP seedS k t i a e

theorem startDefined (h r seedP : M) : Definable (Start h r seedP) := by
  unfold Definable Start atom le
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_or
    | apply dp_and
    | apply dp_ex

theorem stepDefined (h rows k t : M) : Definable₂ (Step h rows k t) := by
  unfold Definable₂ Step
  apply dp_or
  · unfold atom
    repeat' first
      | apply app₁ NormImages.wfDefined
      | apply SelfInner.admittedDef
      | apply app₄ Key.defGraph
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_and
      | apply dp_ex
  · unfold Absent FiniteCut.At atom
    repeat' first
      | apply app₁ NormImages.wfDefined
      | apply SelfInner.admittedDef
      | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
      | apply dp_bit
      | apply dp_mark
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_ex

theorem goodDefined (h r seedP seedS k t : M) :
    Definable (Good h r seedP seedS k t) := by
  unfold Definable Good atom
  repeat' first
    | apply ResponsePrefixes.responseDef
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem startCode (h r seedP : M) :
    ∃ starts, ∀ point, bit starts point ↔ Start h r seedP point := by
  obtain ⟨starts,spec,_⟩ := Names.code_of (startDefined h r seedP) seedP (by
    rintro point ⟨i,a,e,q,rfl,_,_,hit,_,_⟩
    exact Names.bit_lt hit)
  exact ⟨starts,spec⟩

theorem Good.unpack (good : Good h r seedP seedS k t (pair (atom 4 i a) e)) :
    WF a ∧ Assignment.Admissible (names h) e ∧
      Responds h r seedP seedS k t i a e := by
  obtain ⟨j,b,f,equal,wf,typed,response⟩ := good
  have points := pair_inj equal
  have binders := (pair_inj (pair_inj points.1).2).1
  have bodies := (pair_inj (pair_inj (pair_inj points.1).2).2).1
  simpa only [binders,bodies,points.2] using (And.intro wf (And.intro typed response))

theorem startGood (source : Start h r seedP point) :
    Good h r seedP seedS k t point := by
  obtain ⟨i,a,e,q,rfl,wf,typed,hit,rank,within⟩ := source
  exact ⟨i,a,e,rfl,wf,typed,
    ResponsePrefixes.parentRespondsBelow hit rank within typed⟩

theorem stepGood {first second target : M}
    (rule : Step h rows k t (pair first second) target)
    (good : Good h r seedP seedS k t first) :
    Good h r seedP seedS k t target := by
  rcases rule with
    ⟨i,a,e,j,b,f,key,premises,result,wa,wb,typed,admitted,left,right⟩ |
    ⟨i,a,b,e,premises,result,wa,wb,absent,typed,_,small,condition⟩
  · have source : Good h r seedP seedS k t (pair (atom 4 i a) e) :=
      (pair_inj premises).1 ▸ good
    have reads := Good.unpack source
    have binders := Patch.sameBinder left right
    subst j
    exact result.symm ▸ ⟨i,b,f,rfl,wb,admitted,
      ResponsePrefixes.Responds.alias reads.2.2 wa wb typed admitted left right⟩
  · have source : Good h r seedP seedS k t (pair (atom 4 i (atom 3 a b)) e) :=
      (pair_inj premises).1 ▸ good
    have reads := Good.unpack source
    exact result.symm ▸ ⟨i,b,e,rfl,wb,typed,
      ResponsePrefixes.Responds.drop reads.2.2 wa absent typed small condition⟩

theorem derivedGood (initial : ∀ point, bit starts point ↔ Start h r seedP point)
    (derived : InternalHorn.Derived (Step h rows k t) starts k point) :
    Good h r seedP seedS k t point :=
  InternalHorn.invariant (goodDefined h r seedP seedS k t)
    (fun point _ hit => startGood ((initial point).mp hit))
    (fun _ _ _ _ rule first _ => stepGood rule first) derived

/-- One actual internal code contains all binders and all currently
active rows at once. Its invariant is proved from the source rows,
not supplied as a joint-consistency hypothesis. -/
theorem complete (h r seedP seedS rows k t : M) :
    ∃ starts closed,
      (∀ point, bit starts point ↔ Start h r seedP point) ∧
      (∀ point, bit closed point ↔
        InternalHorn.Derived (Step h rows k t) starts k point) ∧
      InternalHorn.Closed (Step h rows k t) starts k closed ∧
      (∀ point, bit closed point → Good h r seedP seedS k t point) := by
  obtain ⟨starts,initial⟩ := startCode h r seedP
  obtain ⟨closed,spec,closure⟩ := InternalHorn.least (stepDefined h rows k t) starts k
  exact ⟨starts,closed,initial,spec,closure,
    fun point hit => derivedGood initial ((spec point).mp hit)⟩

theorem directDemand
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (source : Good h r seedP seedS k t (pair (atom 4 i a) e))
    {head tail env key : M}
    (law : FiniteResponses.Direct head tail)
    (typed : Assignment.Admissible (names h) env)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) env head key)
    (small : lt (pair tail env) k) : mark t tail env := by
  have source := Good.unpack source
  rcases law with ⟨j,y,b,rfl,wf,safe,sub⟩ | ⟨j,b,rfl,rfl,wf⟩
  · exact ResponsePrefixes.Responds.instanceAt source.2.2 stable
      source.1 source.2.1 first wf safe sub typed second small
  · exact ResponsePrefixes.Responds.selfAt source.2.2 stable
      source.1 source.2.1 first wf typed second small

theorem noNegative
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (source : Good h r seedP seedS k t (pair (atom 4 i a) e))
    {j b env key q : M}
    (wf : WF b) (typed : Assignment.Admissible (names h) env)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) env (atom 4 j b) key)
    (marked : mark seedS (atom 4 j b) env)
    (rank : Degree (atom 4 j b) q) (within : le q r) : False := by
  have source := Good.unpack source
  exact ResponsePrefixes.Responds.excludesNegativeKey source.2.2 stable
    source.1 source.2.1 wf typed first second marked rank within

#print axioms ResponsePrefixes.responseUniform
#print axioms ResponsePrefixes.parentRespondsBelow
#print axioms complete
#print axioms directDemand
#print axioms noNegative
end LTF.RULES.RankTail.ResponseSaturation
