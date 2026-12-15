import LTF.CHOICE.TapeSequence

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable {i j : M}

theorem below (h : lt i j) : r (D.label i) (D.label j) := by
  let P := fun n => lt i n → r (D.label i) (D.label n)
  have d : Definable P := by
    have eq (n : M) : P n ↔ lt i n → ∃ a b,
        D.digits.atStep i = a ∧ D.digits.atStep n = b ∧ r (D.read a) (D.read b) := by
      constructor
      · exact fun f l => ⟨_,_,rfl,rfl,f l⟩
      intro f l
      obtain ⟨a,b,ha,hb,u⟩ := f l
      subst a b
      exact u
    simp only [Definable,eq]
    apply dp_imp (dp_lt (dt_const i) (dt_var 0))
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ (R := fun i j : M => D.digits.atStep i = j) D.digits.defined (dt_const i) (dt_var 1))
      (dp_and (app₂ (R := fun i j : M => D.digits.atStep i = j) D.digits.defined (dt_var 2) (dt_var 0))
        (app₂ D.edge (dt_var 1) (dt_var 0)))
  suffices P j from this h
  apply induction_on j d
  · exact fun l => (not_lt_zero _ l).elim
  intro n ih low
  exact (D.nextLabel n _).mpr ((lt_succ.mp low).imp ih (congrArg D.label))

theorem inject {i j : M} (e : D.label i = D.label j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (D.base.toSets.irrefl _ (e ▸ D.below l : r (D.label j) (D.label j))).elim
  · exact l
  exact (D.base.toSets.irrefl _ (e ▸ D.below l : r (D.label j) (D.label j))).elim

theorem members (n : M) (x : X) : r x (D.label n) ↔ ∃ i, lt i n ∧ D.label i = x := by
  suffices ∀ j : M, r (D.read j) (D.label n) → ∃ i, lt i n ∧ D.label i = D.read j by
    constructor
    · intro h
      have g := this (D.quote x)
      rw [D.read_quote] at g
      exact g h
    rintro ⟨i,l,rfl⟩
    exact D.below l
  intro j
  let P := fun n => r (D.read j) (D.label n) → ∃ i, lt i n ∧ D.label i = D.read j
  have d : Definable P := by
    have eq (n : M) : r (D.read j) (D.label n) ↔
        ∃ a, D.digits.atStep n = a ∧ r (D.read j) (D.read a) :=
      ⟨fun h => ⟨_,rfl,h⟩,fun ⟨a,e,h⟩ => by subst a; exact h⟩
    simp only [Definable,P,eq]
    apply dp_imp
    · apply dp_ex
      exact dp_and (app₂ (R := fun i j : M => D.digits.atStep i = j) D.digits.defined (dt_var 1) (dt_var 0))
        (app₂ D.edge (dt_const j) (dt_var 0))
    apply dp_ex
    exact dp_and (dp_lt (dt_var 0) (dt_var 1)) (app₂ D.labelDef (dt_var 0) (dt_const j))
  apply induction_on n d
  · exact fun m => (D.zeroLabel _ m).elim
  intro i h k
  rcases (D.nextLabel i _).mp k with old | e
  · obtain ⟨v,g,t⟩ := h old
    exact ⟨v,lt_succ.mpr (.inl g),t⟩
  exact ⟨i,lt_succ_self _,e.symm⟩

include D in
theorem tag (k : Nat) (x : X) : ∃ p, Atomic.Tagged r k p x := by
  obtain ⟨p,h⟩ := D.base.rows.op (D.label (num k)) x
  exact ⟨p,_,D.stdLabel k,h⟩

include D in
theorem node (k : Nat) (x y : X) : ∃ p, Atomic.Node r k p x y := by
  obtain ⟨z,h⟩ := D.base.rows.op x y
  obtain ⟨p,g⟩ := D.tag k z
  exact ⟨p,z,h,g⟩

#print axioms members
end LTF.CHOICE.TapeModel.Data
