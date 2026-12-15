import LTF.RULES.SelectorTransport

/-! Erasing a padding coordinate back to the default never increases
the assignment code when the stored value is at least one.  This is
proved by internal recursion through the actual pair-list encoding.
It yields an order comparison after every pair of least updates,
without assuming that arbitrary least updates are monotone. -/
namespace LTF.RULES.PaddingOrder
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Assignment (Change)
open Choice (Next chart)
open Tower (selector)
variable {M : Type} [Ops M] [IsPA M]
variable {e f g v w u i j x z : M}

private theorem eraseDefined :
    Definable (fun i : M => ∀ e z, Lookup e i z → le (num 1) z →
      ∃ v, Change e i (num 1) v ∧ le v e) := by
  unfold Definable Change le
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_ex
    | apply dp_all

/-- This includes an exhausted list: replacing its default by itself
can leave the empty list unchanged. -/
theorem erase (value : Lookup e i z) (positive : le (num 1) z) :
    ∃ v, Change e i (num 1) v ∧ le v e := by
  suffices ∀ e z, Lookup e i z → le (num 1) z →
      ∃ v, Change e i (num 1) v ∧ le v e from this e z value positive
  apply induction_on i eraseDefined
  · intro e z value positive
    rcases H.zero_or_pair e with rfl | ⟨a,t,rfl⟩
    · exact ⟨num 0,⟨Assignment.nilValue _,fun _ _ _ h => h⟩,le_refl _⟩
    · have same := Diagonal.unique (Assignment.first a t) value
      rw [← same] at positive
      refine ⟨pair (num 1) t,⟨Assignment.first _ _,?_⟩,
        SelectorTransport.pairMono positive (le_refl t)⟩
      intro k different y read
      obtain ⟨k,rfl⟩ := (zero_or_succ k).resolve_left different
      exact (Assignment.tail (num 1) t k y).mpr
        ((Assignment.tail a t k y).mp read)
  · intro i ih e z value positive
    rcases H.zero_or_pair e with rfl | ⟨a,t,rfl⟩
    · exact ⟨num 0,⟨Assignment.nilValue _,fun _ _ _ h => h⟩,le_refl _⟩
    · obtain ⟨v,change,small⟩ :=
        ih t z ((Assignment.tail a t i z).mp value) positive
      refine ⟨pair a v,⟨(Assignment.tail a v i (num 1)).mpr change.1,?_⟩,
        SelectorTransport.pairMono (le_refl a) small⟩
      intro k different y read
      rcases zero_or_succ k with rfl | ⟨k,rfl⟩
      · exact Diagonal.unique (Assignment.first a t) read ▸ Assignment.first a v
      · exact (Assignment.tail a v k y).mpr
          (change.2 k (fun eq => different (congrArg S eq)) y
            ((Assignment.tail a t k y).mp read))

/-- The two orders of distinct-coordinate replacement describe
exactly the same set of output assignment codes. -/
theorem changeCommutes (different : i ≠ j)
    (padding : Change e j z f) (source : Change e i x v) :
    Change f i x w ↔ Change v j z w := by
  have forward {a b c d k l y t : M} (ne : k ≠ l)
      (first : Change a l t b) (second : Change a k y c)
      (last : Change b k y d) : Change c l t d := by
    refine ⟨last.2 l (Ne.symm ne) t first.1,?_⟩
    intro m away value read
    by_cases atBinder : m = k
    · subst m
      exact Diagonal.unique second.1 read ▸ last.1
    · exact last.2 m atBinder value
        (first.2 m away value ((SubstitutionEnv.away second atBinder).mp read))
  exact ⟨forward different padding source,forward (Ne.symm different) source padding⟩

theorem nextCommutes (different : i ≠ j)
    (padding : Change e j z f) (source : Change e i x v)
    (target : Next f i x w) : Next v j z w :=
  ⟨(changeCommutes different padding source).mp target.1,
    fun u low alternative => target.2 u low
      ((changeCommutes different padding source).mpr alternative)⟩

/-- The source update is least.  The target need not be least for
this comparison: erasing its padding gives a smaller admissible
candidate for the source update. -/
theorem leastBelow (different : i ≠ j)
    (original : Lookup e j (num 1)) (padding : Change e j z f)
    (positive : le (num 1) z) (source : Next e i x v)
    (target : Change f i x w) : le v w := by
  have stored := target.2 j (Ne.symm different) z padding.1
  obtain ⟨u,removed,small⟩ := erase stored positive
  have candidate : Change e i x u := by
    refine ⟨removed.2 i different x target.1,?_⟩
    intro k other y read
    by_cases atPadding : k = j
    · subst k
      rw [Diagonal.unique read original]
      exact removed.1
    · exact removed.2 k atPadding y
        (target.2 k other y (padding.2 k atPadding y read))
  exact le_trans (le_of_not_lt (fun low => source.2 u low candidate)) small

/-- The order at the root is explicit.  Unlike every later least
update, an arbitrary source spelling can contain redundant defaults. -/
def Relation (j z e f : M) :=
  Lookup e j (num 1) ∧ Change e j z f ∧ le e f

theorem relationDefined : Definable₄ (Relation (M := M)) := by
  unfold Definable₄ Relation Change le
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all

theorem initial (room : le e j) (nondefault : z ≠ num 1)
    (padding : Change e j z f) : Relation j z e f := by
  refine ⟨SelectorTransport.lookupAbove room,padding,?_⟩
  apply le_of_not_lt
  intro smaller
  have hidden := SelectorTransport.lookupAbove
    (.inl (lt_of_lt_of_le smaller room))
  exact nondefault (Diagonal.unique padding.1 hidden)

theorem Relation.after (relation : Relation j z e f)
    (positive : le (num 1) z) (different : i ≠ j)
    (source : Next e i x v) (target : Next f i x w) : Relation j z v w := by
  obtain ⟨default,change⟩ := SelectorTransport.afterUpdates different relation.1
    relation.2.1 source.1 target.1
  exact ⟨default,change,leastBelow different relation.1 relation.2.1
    positive source target.1⟩

theorem Relation.selected {binder body witness : M}
    (relation : Relation j z e f)
    (source : chart selector binder body e witness) :
    chart selector binder body f witness :=
  SelectorTransport.selectorMove (add_le_add_right relation.2.2 body)
    (fun h target => SelectorTransport.reflectDefault (Assignment.defaultDomain h)
      relation.1 relation.2.1 target) source

/-- The target successor is the exact least padding image of the
source successor, so one finite image relation can serve all rows. -/
theorem Relation.nextImage (relation : Relation j z e f)
    (different : i ≠ j) (source : Next e i x v) (target : Next f i x w) :
    Next v j z w :=
  nextCommutes different relation.2.1 source.1 target

#print axioms erase
#print axioms nextCommutes
#print axioms leastBelow
#print axioms Relation.after
#print axioms Relation.selected
end LTF.RULES.PaddingOrder
