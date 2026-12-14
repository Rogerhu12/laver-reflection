import LTF.RULES.PaddingOrder
import LTF.RULES.Definable3

/-! A comparison for genuinely different assignments. All source
values are at least the default; target values dominate them at the
same coordinates. A protected archive retains every old value needed
to reflect admitted levels through subsequent binder updates. -/
namespace LTF.RULES.EnvironmentOrder
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Assignment (Change Admissible)
open Choice (Next chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {e f g v w i x cut : M}

def AboveDefault (e : M) :=
  ∀ i x, Lookup e i x → le (num 1) x

def Below (e f : M) :=
  ∀ i x y, Lookup e i x → Lookup f i y → le x y

def Covers (cut e f : M) :=
  ∀ i x, Lookup e i x →
    x = num 1 ∨ Lookup f i x ∨ ∃ j, le cut j ∧ Lookup f j x

theorem aboveDefined : Definable (AboveDefault (M := M)) := by
  unfold Definable AboveDefault
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0)
  exact dp_or (dp_lt (dt_const (num 1)) (dt_var 0))
    (dp_eq (dt_const (num 1)) (dt_var 0))

theorem belowDefined : Definable₂ (Below (M := M)) := by
  unfold Definable₂ Below
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact Assignment.dpLookup (dt_var 3) (dt_var 2) (dt_var 1)
  apply dp_imp
  · exact Assignment.dpLookup (dt_var 4) (dt_var 2) (dt_var 0)
  exact dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0))

theorem sameDefined : Definable₂ (Copy.Same (M := M)) := by
  unfold Definable₂ Copy.Same
  apply dp_all
  apply dp_all
  exact dp_iff
    (Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0))
    (Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0))

theorem coversDefined : Definable₃ (Covers (M := M)) := by
  unfold Definable₃ Covers
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0)
  apply dp_or
  · exact dp_eq (dt_var 0) (dt_const (num 1))
  apply dp_or
  · exact Assignment.dpLookup (dt_var 4) (dt_var 1) (dt_var 0)
  apply dp_ex
  exact dp_and
    (dp_or (dp_lt (dt_var 3) (dt_var 0)) (dp_eq (dt_var 3) (dt_var 0)))
    (Assignment.dpLookup (dt_var 5) (dt_var 0) (dt_var 1))

private theorem onePair (a b : M) : le (num 1) (pair a b) := by
  rw [numeral 0]
  exact succ_le_of_lt (pair_pos a b)

theorem named {h z : M} (domain : names h z) : le (num 1) z := by
  rcases Names.inspect domain with ⟨a,b,rfl,_⟩ | ⟨a,rfl,_⟩ |
    ⟨a,rfl,_,_⟩ | ⟨a,rfl,_⟩
  · exact onePair _ _
  · exact onePair _ _
  · exact onePair _ _
  · exact onePair _ _

theorem admitted {h : M} (typed : Admissible (names h) e) : AboveDefault e :=
  fun i x read => named (typed i x read)

private theorem consSame {a e f : M} (same : Copy.Same e f) :
    Copy.Same (pair a e) (pair a f) := by
  intro i x
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · constructor
    · intro read
      rw [Diagonal.unique read (Assignment.first a e)]
      exact Assignment.first a f
    · intro read
      rw [Diagonal.unique read (Assignment.first a f)]
      exact Assignment.first a e
  · exact (Assignment.tail a e i x).trans
      ((same i x).trans (Assignment.tail a f i x).symm)

private theorem representDefined :
    Definable (fun f : M => ∀ e, AboveDefault e → Below e f →
      ∃ v, Copy.Same e v ∧ le v f) := by
  unfold Definable
  apply dp_all
  apply dp_imp
  · exact app₁ aboveDefined (dt_var 0)
  apply dp_imp
  · exact app₂ belowDefined (dt_var 0) (dt_var 1)
  apply dp_ex
  exact dp_and (app₂ sameDefined (dt_var 1) (dt_var 0))
    (dp_or (dp_lt (dt_var 0) (dt_var 2)) (dp_eq (dt_var 0) (dt_var 2)))

/-- The representing code is built by internal recursion on the
target pair-list. The empty-target case uses the source lower bound
one; without that bound a source zero at a remote coordinate would
invalidate this conclusion. -/
theorem represent (positive : AboveDefault e) (order : Below e f) :
    ∃ v, Copy.Same e v ∧ le v f := by
  suffices ∀ e, AboveDefault e → Below e f →
      ∃ v, Copy.Same e v ∧ le v f from this e positive order
  apply strong_induction_on f representDefined
  intro f ih e positive order
  rcases H.zero_or_pair f with rfl | ⟨a,t,rfl⟩
  · refine ⟨num 0,?_,le_refl _⟩
    intro i x
    constructor
    · intro read
      have eq := le_antisymm
        (order i x (num 1) read (Assignment.nilValue i)) (positive i x read)
      rw [eq]
      exact Assignment.nilValue i
    · intro read
      obtain ⟨y,old⟩ := Diagonal.existsLookup e i
      have eq := le_antisymm
        (order i y (num 1) old (Assignment.nilValue i)) (positive i y old)
      rw [Diagonal.unique read (Assignment.nilValue i),← eq]
      exact old
  · obtain ⟨b,q,equivalent⟩ := Assignment.split e
    have tailPositive : AboveDefault q := by
      intro i x read
      exact positive (S i) x
        ((equivalent (S i) x).mpr ((Assignment.tail b q i x).mpr read))
    have tailOrder : Below q t := by
      intro i x y left right
      exact order (S i) x y
        ((equivalent (S i) x).mpr ((Assignment.tail b q i x).mpr left))
        ((Assignment.tail a t i y).mpr right)
    obtain ⟨v,same,small⟩ := ih t (snd_lt_pair a t) q tailPositive tailOrder
    have headOrder : le b a :=
      order (num 0) b a ((equivalent (num 0) b).mpr (Assignment.first b q))
        (Assignment.first a t)
    exact ⟨pair b v,fun i x => (equivalent i x).trans (consSame same i x),
      SelectorTransport.pairMono headOrder small⟩

theorem AboveDefault.after (positive : AboveDefault e)
    (value : le (num 1) x) (step : Change e i x v) : AboveDefault v := by
  intro j y read
  by_cases atBinder : j = i
  · subst j
    rw [Diagonal.unique read step.1]
    exact value
  · exact positive j y ((SubstitutionEnv.away step atBinder).mp read)

theorem Below.after (order : Below e f)
    (left : Change e i x v) (right : Change f i x w) : Below v w := by
  intro j a b first second
  by_cases atBinder : j = i
  · subst j
    rw [Diagonal.unique first left.1,Diagonal.unique second right.1]
    exact le_refl _
  · exact order j a b ((SubstitutionEnv.away left atBinder).mp first)
      ((SubstitutionEnv.away right atBinder).mp second)

theorem leastBelow (positive : AboveDefault e) (order : Below e f)
    (value : le (num 1) x) (left : Next e i x v) (right : Change f i x w) :
    le v w := by
  obtain ⟨u,same,small⟩ :=
    represent (positive.after value left.1) (order.after left.1 right)
  have candidate : Change e i x u :=
    ⟨(same i x).mp left.1.1,
      fun j different y read => (same j y).mp (left.1.2 j different y read)⟩
  exact le_trans (le_of_not_lt (fun low => left.2 u low candidate)) small

theorem Covers.levels (cover : Covers cut e f) :
    ∀ h, Admissible (names h) f → Admissible (names h) e := by
  intro h typed i x read
  rcases cover i x read with rfl | atName | ⟨j,_,atArchive⟩
  · exact Assignment.defaultDomain h
  · exact typed i x atName
  · exact typed j x atArchive

theorem Covers.after (cover : Covers cut e f) (low : lt i cut)
    (left : Change e i x v) (right : Change f i x w) : Covers cut v w := by
  intro k y read
  by_cases atBinder : k = i
  · subst k
    rw [Diagonal.unique read left.1]
    exact .inr (.inl right.1)
  · rcases cover k y ((SubstitutionEnv.away left atBinder).mp read) with
      default | atName | ⟨j,large,atArchive⟩
    · exact .inl default
    · exact .inr (.inl (right.2 k atBinder y atName))
    · have different : j ≠ i := by
        intro eq
        have small := lt_of_lt_of_le low large
        rw [eq] at small
        exact lt_irrefl _ small
      exact .inr (.inr ⟨j,large,right.2 j different y atArchive⟩)

def Relation (cut e f : M) :=
  AboveDefault e ∧ Below e f ∧ Covers cut e f ∧ le e f

theorem relationDefined : Definable₃ (Relation (M := M)) := by
  unfold Definable₃ Relation
  exact dp_and (app₁ aboveDefined (dt_var 1))
    (dp_and (app₂ belowDefined (dt_var 1) (dt_var 2))
      (dp_and (app₃ coversDefined (dt_var 0) (dt_var 1) (dt_var 2))
        (dp_or (dp_lt (dt_var 1) (dt_var 2)) (dp_eq (dt_var 1) (dt_var 2)))))

theorem Relation.after (relation : Relation cut e f) (low : lt i cut)
    (value : le (num 1) x) (left : Next e i x v) (right : Next f i x w) :
    Relation cut v w :=
  ⟨relation.1.after value left.1,relation.2.1.after left.1 right.1,
    relation.2.2.1.after low left.1 right.1,
    leastBelow relation.1 relation.2.1 value left right.1⟩

theorem Relation.selected {binder body witness : M}
    (relation : Relation cut e f)
    (source : chart selector binder body e witness) :
    chart selector binder body f witness :=
  SelectorTransport.selectorMove (add_le_add_right relation.2.2.2 body)
    relation.2.2.1.levels source

#print axioms named
#print axioms represent
#print axioms leastBelow
#print axioms Relation.after
#print axioms Relation.selected
end LTF.RULES.EnvironmentOrder
