import LTF.RULES.EnvironmentMax
import LTF.RULES.RawNameBound

/-! An internal finite archive stores every nondefault value of a
source assignment above a protected coordinate cutoff. Each added
value is an existing domain label. All original low-coordinate reads,
all nondefault existing values, and pointwise order are retained. -/
namespace LTF.RULES.EnvironmentArchive
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Assignment (Admissible)
open Choice (Next)
open Tower (names)
open EnvironmentOrder (Below Covers)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h cut e f g v c : M}

def Prefix (cut e f : M) :=
  ∀ i, lt i cut → ∀ x, Lookup e i x ↔ Lookup f i x

def Retains (e f : M) :=
  ∀ i x, Lookup e i x → x = num 1 ∨ Lookup f i x

def Extension (cut e f : M) :=
  Below e f ∧ le e f ∧ Prefix cut e f ∧ Retains e f

def Archive (cut source target : M) :=
  ∀ i x, Lookup source i x →
    x = num 1 ∨ ∃ j, le cut j ∧ Lookup target j x

theorem belowTrans (left : Below e f) (right : Below f g) : Below e g := by
  intro i x z first last
  obtain ⟨y,middle⟩ := Diagonal.existsLookup f i
  exact le_trans (left i x y first middle) (right i y z middle last)

theorem retainsTrans (left : Retains e f) (right : Retains f g) : Retains e g := by
  intro i x read
  exact (left i x read).elim Or.inl (right i x)

theorem Extension.refl (cut e : M) : Extension cut e e := by
  refine ⟨?_,le_refl _,fun _ _ _ => Iff.rfl,fun _ _ read => .inr read⟩
  intro i x y hx hy
  rw [Diagonal.unique hx hy]
  exact le_refl _

theorem Extension.trans (left : Extension cut e f) (right : Extension cut f g) :
    Extension cut e g :=
  ⟨belowTrans left.1 right.1,le_trans left.2.1 right.2.1,
    fun i small x => (left.2.2.1 i small x).trans (right.2.2.1 i small x),
    retainsTrans left.2.2.2 right.2.2.2⟩

theorem Archive.move (archive : Archive cut e f) (retains : Retains f g) :
    Archive cut e g := by
  intro i x read
  rcases archive i x read with default | ⟨j,large,stored⟩
  · exact .inl default
  · exact (retains j x stored).elim Or.inl (fun new => .inr ⟨j,large,new⟩)

theorem Archive.covers (archive : Archive cut e f) : Covers cut e f :=
  fun i x read => (archive i x read).elim Or.inl (fun high => .inr (.inr high))

theorem Prefix.agree (agreement : Prefix cut e f) (formed : WF c) (small : lt c cut) :
    DistAgreement.Agree c e f :=
  fun i free x => agreement i (lt_trans (RawTree.freeNameSmall formed free) small) x

private theorem prefixDefined : Definable₃ (Prefix (M := M)) := by
  unfold Definable₃ Prefix
  apply dp_all
  apply dp_imp
  · exact dp_lt (dt_var 0) (dt_var 1)
  apply dp_all
  exact dp_iff
    (Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0))
    (Assignment.dpLookup (dt_var 4) (dt_var 1) (dt_var 0))

private theorem retainsDefined : Definable₂ (Retains (M := M)) := by
  unfold Definable₂ Retains
  apply dp_all
  apply dp_all
  exact dp_imp
    (Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0))
    (dp_or (dp_eq (dt_var 0) (dt_const (num 1)))
      (Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0)))

private theorem extensionDefined : Definable₃ (Extension (M := M)) := by
  unfold Definable₃ Extension
  exact dp_and (app₂ EnvironmentOrder.belowDefined (dt_var 1) (dt_var 2))
    (dp_and (dp_or (dp_lt (dt_var 1) (dt_var 2)) (dp_eq (dt_var 1) (dt_var 2)))
      (dp_and (app₃ prefixDefined (dt_var 0) (dt_var 1) (dt_var 2))
        (app₂ retainsDefined (dt_var 1) (dt_var 2))))

/-- A fresh archive coordinate lies above both requested lower bounds.
The same operation supplies the order, prefix, and retention proofs. -/
theorem padValue (typed : Admissible (names h) e) (cut floor z : M)
    (domain : names h z) (nondefault : z ≠ num 1) :
    ∃ j f, lt floor j ∧ lt cut j ∧ Next e j z f ∧
      Admissible (names h) f ∧ Extension cut e f := by
  let j := S (add (add e cut) floor)
  have floorLow : lt floor j :=
    lt_of_le_of_lt (le_add_left (add e cut) floor) (lt_succ_self _)
  have cutLow : lt cut j :=
    lt_of_le_of_lt
      (le_trans (le_add_left e cut) (le_add_right (add e cut) floor))
      (lt_succ_self _)
  have room : le e j :=
    .inl (lt_of_le_of_lt
      (le_trans (le_add_right e cut) (le_add_right (add e cut) floor))
      (lt_succ_self _))
  have original := SelectorTransport.lookupAbove room
  obtain ⟨f,next⟩ := Choice.nextExists e j z
  have relation := PaddingOrder.initial room nondefault next.1
  refine ⟨j,f,floorLow,cutLow,next,Assignment.preserves typed domain next.1,
    ?_,relation.2.2,?_,?_⟩
  · intro i x y left right
    by_cases atPadding : i = j
    · subst i
      rw [Diagonal.unique left original,Diagonal.unique right next.1.1]
      exact EnvironmentOrder.named domain
    · rw [Diagonal.unique left ((SubstitutionEnv.away next.1 atPadding).mp right)]
      exact le_refl _
  · intro i small x
    have different : i ≠ j := by
      intro eq
      have low := lt_trans small cutLow
      rw [eq] at low
      exact lt_irrefl _ low
    exact (SubstitutionEnv.away next.1 different).symm
  · intro i x read
    by_cases atPadding : i = j
    · subst i
      exact .inl (Diagonal.unique read original)
    · exact .inr (next.1.2 i atPadding x read)

private def Before (cut source k target : M) :=
  ∀ i, lt i k → ∀ x, Lookup source i x →
    x = num 1 ∨ ∃ j, le cut j ∧ Lookup target j x

private theorem beforeDefined (cut source : M) : Definable₂ (Before cut source) := by
  unfold Definable₂ Before
  apply dp_all
  apply dp_imp
  · exact dp_lt (dt_var 0) (dt_var 1)
  apply dp_all
  apply dp_imp
  · exact Assignment.dpLookup (dt_const source) (dt_var 1) (dt_var 0)
  apply dp_or
  · exact dp_eq (dt_var 0) (dt_const (num 1))
  apply dp_ex
  exact dp_and
    (dp_or (dp_lt (dt_const cut) (dt_var 0)) (dp_eq (dt_const cut) (dt_var 0)))
    (Assignment.dpLookup (dt_var 4) (dt_var 0) (dt_var 1))

private theorem beforeMove {k : M}
    (before : Before cut e k f) (retains : Retains f g) : Before cut e k g := by
  intro i small x read
  rcases before i small x read with default | ⟨j,large,stored⟩
  · exact .inl default
  · exact (retains j x stored).elim Or.inl (fun new => .inr ⟨j,large,new⟩)

/-- The number of archived positions is an internal model element,
not an external list of the source values. -/
theorem archive (source : Admissible (names h) e)
    (target : Admissible (names h) f) (cut : M) :
    ∃ g, Admissible (names h) g ∧ Extension cut f g ∧ Archive cut e g := by
  let P := fun k => ∃ g, Admissible (names h) g ∧
    Extension cut f g ∧ Before cut e k g
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and (SelfInner.admittedDef (dt_const h) (dt_var 0))
      (dp_and (app₃ extensionDefined (dt_const cut) (dt_const f) (dt_var 0))
        (app₂ (beforeDefined cut e) (dt_var 1) (dt_var 0)))
  have build : P e := by
    apply induction_on e defined
    · exact ⟨f,target,Extension.refl cut f,fun i low => (not_lt_zero i low).elim⟩
    · intro k previous
      obtain ⟨g,typed,extension,before⟩ := previous
      obtain ⟨x,read⟩ := Diagonal.existsLookup e k
      by_cases default : x = num 1
      · refine ⟨g,typed,extension,?_⟩
        intro i small y value
        rcases lt_succ.mp small with old | eq
        · exact before i old y value
        · subst i
          exact .inl ((Diagonal.unique value read).trans default)
      · obtain ⟨j,w,_,high,next,typedW,more⟩ :=
          padValue typed cut (num 0) x (source k x read) default
        refine ⟨w,typedW,extension.trans more,?_⟩
        intro i small y value
        rcases lt_succ.mp small with old | eq
        · exact beforeMove before more.2.2.2 i old y value
        · subst i
          rw [Diagonal.unique value read]
          exact .inr ⟨j,.inl high,next.1.1⟩
  obtain ⟨g,typed,extension,before⟩ := build
  refine ⟨g,typed,extension,?_⟩
  intro i x read
  by_cases small : lt i e
  · exact before i small x read
  · exact .inl (Diagonal.unique read (SelectorTransport.lookupAbove (le_of_not_lt small)))

theorem storedAbove {j z : M} (room : le e j) (stored : Lookup f j z)
    (nondefault : z ≠ num 1) : le e f := by
  apply le_of_not_lt
  intro smaller
  exact nondefault (Diagonal.unique stored
    (SelectorTransport.lookupAbove (.inl (lt_of_lt_of_le smaller room))))

/-- A final default-independent ordinal supplies any desired numeric
lower bound, without changing the protected low-coordinate prefix. -/
theorem enlarge (typed : Admissible (names h) f) (cut floor : M) :
    ∃ g, Admissible (names h) g ∧ Extension cut f g ∧ le floor g := by
  let z : M := Names.ord (num 0) (num 1)
  have nondefault : z ≠ num 1 := by
    intro eq
    have small : lt (num 1) z := snd_lt_pair _ _
    rw [eq] at small
    exact lt_irrefl _ small
  obtain ⟨j,g,low,_,next,typedG,extension⟩ :=
    padValue typed cut floor z (Names.finite_dom (num 1) h) nondefault
  exact ⟨g,typedG,extension,storedAbove (.inl low) next.1.1 nondefault⟩

#print axioms padValue
#print axioms archive
#print axioms enlarge
end LTF.RULES.EnvironmentArchive
