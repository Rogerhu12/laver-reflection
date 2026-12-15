import LTF.RULES.InternalHorn
import LTF.RULES.BinderAllInst
import LTF.RULES.DistRank

/-! Finite Horn propagation for two actual distribution families.
One-binder propagation is consistent with every original negative sign.
A two-binder conflict produces a concrete remaining-binder violation in
the same table that already preserves all instantiation and equality
laws. This does not identify Horn closure with a Boolean completion. -/
namespace LTF.RULES.DistHorn
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e cut seed p s t c major premise target : M}

def Step (i j cut premises target : M) :=
  ∃ x a b, (x = i ∨ x = j) ∧ WF a ∧ WF b ∧ Absent x a ∧
    lt (DistGeneral.code x a b) cut ∧
    premises = pair (atom 4 x (atom 3 a b)) a ∧ target = atom 4 x b

theorem stepDefined (i j cut : M) : Definable₂ (Step i j cut) := by
  unfold Definable₂ Step Absent DistGeneral.code atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem fire {x a b : M} (laws : Free.Laws cut t)
    (small : lt (DistGeneral.code x a b) cut)
    (rule : bit t (DistGeneral.code x a b))
    (first : bit t (atom 4 x (atom 3 a b))) (second : bit t a) :
    bit t (atom 4 x b) := by
  have innerSmall : lt (atom 3 a (atom 4 x b)) cut :=
    lt_trans (Choice.rightSmall 3 (atom 4 x (atom 3 a b))
      (atom 3 a (atom 4 x b))) small
  have implication := ((laws _ small (atom 4 x (atom 3 a b))).2
    (atom 3 a (atom 4 x b)) rfl).mp rule first
  exact ((laws _ innerSmall a).2 (atom 4 x b) rfl).mp implication second

theorem obey (laws : Free.Laws cut t)
    (left : BinderDistribution.DistLaw i cut t)
    (right : BinderDistribution.DistLaw j cut t)
    (step : Step i j cut (pair major premise) target)
    (first : bit t major) (second : bit t premise) : bit t target := by
  obtain ⟨x,a,b,selected,wa,_,absent,small,eq,rfl⟩ := step
  obtain ⟨majorEq,premiseEq⟩ := pair_inj eq
  subst major premise
  have rule : bit t (DistGeneral.code x a b) := by
    rcases selected with rfl | rfl
    · exact left a b wa absent small
    · exact right a b wa absent small
  exact fire laws small rule first second

theorem Step.lower (step : Step i j cut (pair major premise) target) :
    ∃ r, KeyDegree.Degree major r ∧
      RankBoolean.Hull r (atom 3 premise target) := by
  obtain ⟨x,a,b,_,wa,wb,_,_,eq,rfl⟩ := step
  obtain ⟨majorEq,premiseEq⟩ := pair_inj eq
  subst major premise
  obtain ⟨r,degree⟩ := KeyDegree.total (atom 4 x (atom 3 a b))
  exact ⟨r,degree,DistRank.consequent wa wb degree⟩

private theorem positiveBit (table : Table h i e cut t)
    (admitted : Assignment.Admissible (names h) e) (low : lt c cut)
    (positive : Free.Positive (names h) (chart selector) c e) : bit t c :=
  (table.read low).mpr
    ((BinderEval.sound table.2.2.2 low (BinderEval.exceptRefl i e) admitted).1 positive)

private theorem negativeBit (table : Table h i e cut t)
    (admitted : Assignment.Admissible (names h) e) (low : lt c cut)
    (negative : Free.Negative (names h) (chart selector) c e) : ¬ bit t c :=
  fun yes => (BinderEval.sound table.2.2.2 low
    (BinderEval.exceptRefl i e) admitted).2 negative ((table.read low).mp yes)

/-- The complete internal Horn closure for one binder has no original
negative conclusion. The initial requests may be arbitrary formulas. -/
theorem singleConsistent
    (admitted : Assignment.Admissible (names h) e)
    (initial : ∀ a, lt a cut → bit seed a →
      Free.Positive (names h) (chart selector) a e)
    (member : InternalHorn.Derived (Step i i cut) seed cut c)
    (negative : Free.Negative (names h) (chart selector) c e) : False := by
  obtain ⟨t,table⟩ := BinderFilter.complete h i e cut
  have dist : BinderDistribution.DistLaw i cut t :=
    fun _ _ wf absent small => BinderDistribution.distribution table wf absent small
  have closed : InternalHorn.Closed (Step i i cut) seed cut t := by
    refine ⟨fun a low hit => positiveBit table admitted low (initial a low hit),?_⟩
    intro a b c _ step first second
    exact obey table.1 dist dist step first second
  exact negativeBit table admitted member.1 negative (member.2 t closed)

/-- A conflict for the two-binder Horn closure is witnessed by a
specific second-binder rule in an already inhabited common table.
All the other displayed laws and the old whole support are retained. -/
theorem otherViolation (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (initial : ∀ a, lt a cut → bit seed a →
      Free.Positive (names h) (chart selector) a e)
    (member : InternalHorn.Derived (Step i j cut) seed cut c)
    (negative : Free.Negative (names h) (chart selector) c e) :
    ∃ t, Table h i e cut t ∧ Free.Compatible p s cut e t ∧
      (∀ x, BinderDistribution.SelfLaw x cut t) ∧
      KeyTruth.InstLaw cut t ∧ BinderDistribution.DistLaw i cut t ∧
      EqualityCompletion.Law cut t ∧
      ∃ a b, WF a ∧ WF b ∧ Absent j a ∧
        lt (DistGeneral.code j a b) cut ∧
        bit t (atom 4 j (atom 3 a b)) ∧ bit t a ∧ ¬ bit t (atom 4 j b) := by
  obtain ⟨t,table,compatible,self,inst,dist,equality⟩ :=
    BinderAllInst.joint old admitted i cut
  have starts : ∀ a, lt a cut → bit seed a → bit t a :=
    fun a low hit => positiveBit table admitted low (initial a low hit)
  obtain ⟨major,premise,target,_,step,first,second,denied⟩ :=
    InternalHorn.violation member starts (negativeBit table admitted member.1 negative)
  obtain ⟨x,a,b,selected,wa,wb,absent,small,eq,rfl⟩ := step
  obtain ⟨majorEq,premiseEq⟩ := pair_inj eq
  subst major premise
  rcases selected with rfl | rfl
  · exact (denied (fire table.1 small (dist a b wa absent small) first second)).elim
  · exact ⟨t,table,compatible,self,inst,dist,equality,
      a,b,wa,wb,absent,small,first,second,denied⟩

/-- The outstanding consequent is read by a genuine strictly lower
persistent support. Its composite code is allowed to exceed that rank.
The witness is a table and a false bit, not an invented old negative sign. -/
theorem reducedViolation (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (initial : ∀ a, lt a cut → bit seed a →
      Free.Positive (names h) (chart selector) a e)
    (member : InternalHorn.Derived (Step i j cut) seed cut c)
    (negative : Free.Negative (names h) (chart selector) c e) :
    ∃ t a b r u v, Table h i e cut t ∧
      Free.Compatible p s cut e t ∧
      KeyTruth.InstLaw cut t ∧ BinderDistribution.DistLaw i cut t ∧
      EqualityCompletion.Law cut t ∧
      WF a ∧ WF b ∧ Absent j a ∧
      lt (DistGeneral.code j a b) cut ∧
      KeyDegree.Degree (atom 4 j (atom 3 a b)) r ∧
      RankBoolean.Hull r (atom 3 a (atom 4 j b)) ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      RankPersistent.RankedLive (names h) (chart selector) r u v ∧
      Free.Compatible u v cut e t ∧
      bit t (atom 4 j (atom 3 a b)) ∧
      ¬ bit t (atom 3 a (atom 4 j b)) := by
  obtain ⟨t,table,compatible,_,inst,dist,equality,a,b,wa,wb,absent,
    small,first,second,denied⟩ :=
    otherViolation old admitted initial member negative
  obtain ⟨r,degree⟩ := KeyDegree.total (atom 4 j (atom 3 a b))
  obtain ⟨u,v,left,right,live,_⟩ := DistRank.prepare old wa wb degree
  have innerSmall : lt (atom 3 a (atom 4 j b)) cut :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b))) small
  have noInner : ¬ bit t (atom 3 a (atom 4 j b)) :=
    fun yes => denied (((table.1 _ innerSmall a).2 (atom 4 j b) rfl).mp yes second)
  exact ⟨t,a,b,r,u,v,table,compatible,inst,dist,equality,
    wa,wb,absent,small,degree,DistRank.consequent wa wb degree,
    left,right,live,compatible.pull (RankSlice.includes left right),first,noInner⟩

#print axioms stepDefined
#print axioms Step.lower
#print axioms singleConsistent
#print axioms otherViolation
#print axioms reducedViolation
end LTF.RULES.DistHorn
