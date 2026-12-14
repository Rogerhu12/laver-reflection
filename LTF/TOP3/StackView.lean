import LTF.TOP3.StackBound

/-! Removing any internal number of the newest guards is
single valued. The older guard values remain unchanged. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def Same (x : M) := ∃ y, x = pair y y

def Remove (_ : M) (a : M) (_ : M) (b : M) :=
  ∃ x y g, a = pair x y ∧ b = pair (pair x g) y

def View (n x y : M) := Fold Same Remove n (pair x y)

theorem viewDef : Definable₄ (fun n x y (_ : M) => View n x y) := by
  have a : Definable (Same (M := M)) := by unfold Same pair; definable
  have b : Definable₄ (Remove (M := M)) := by unfold Definable₄ Remove pair; definable
  unfold Definable₄ View
  exact app₂ (foldDef a b) (dt_var 0) (dt_pair (dt_var 1) (dt_var 2))

theorem dpView {N : Nat} {u v w : (Fin N → M) → M} (p : DT u) (q : DT v) (e : DT w) :
    DP (fun z => View (u z) (v z) (w z)) :=
  app₄ (R := fun i x y (_ : M) => View i x y) viewDef p q e (dt_const (num 0))

theorem viewZero : View (num 0) x y ↔ x = y := by
  unfold View
  rw [base]
  constructor
  · rintro ⟨z,e⟩
    exact (pair_inj e).1.trans (pair_inj e).2.symm
  rintro rfl
  exact ⟨_,rfl⟩

theorem viewNext : View (S n) (pair x g) y ↔ View n x y := by
  unfold View
  rw [more]
  constructor
  · rintro ⟨u,v,q,_,a,b,t,rfl,e⟩
    obtain ⟨l,rfl⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj l
    exact q
  exact fun h => ⟨_,_,h,h,_,_,_,rfl,rfl⟩

theorem view (n : M) (a : Live K (add i n) x) :
    ∃ y, View n x y ∧ Live K i y ∧ ∀ z, View n x z → z = y := by
  let P := fun n : M => ∀ x, Live K (add i n) x →
    ∃ y, View n x y ∧ Live K i y ∧ ∀ z, View n x z → z = y
  have d : Definable P := by
    unfold Definable P
    repeat' first
      | apply dpView
      | apply app₂ (liveDef K)
      | apply dp_all
      | apply dp_ex
      | apply dp_imp
      | apply dp_and
      | apply dp_eq
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices P n from this x a
  apply induction_on n d
  · intro x o
    rw [add_zero] at o
    exact ⟨x,viewZero.mpr rfl,o,fun _ t => (viewZero.mp t).symm⟩
  intro j ih u l
  rw [add_succ] at l
  obtain ⟨v,g,_,rfl,b,_⟩ := liveStep.mp l
  obtain ⟨y,q,k,r⟩ := ih v b
  exact ⟨y,viewNext.mpr q,k,fun z w => r z (viewNext.mp w)⟩

theorem viewLive (a : Live K (add i n) x) (q : View n x y) : Live K i y := by
  obtain ⟨u,_,b,v⟩ := view n a
  rwa [v y q]

#print axioms view
end LTF.TOP3.Command.Age.Stack
