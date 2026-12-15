import LTF.CHOICE.TapeLabels
import LTF.DESCENT.Code

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)
open Diagonal (atom)
open Choice (negCode)
open RawTree
variable {i j n p t u : M}

def Shape (p t : M) (x : X) :=
  (∃ i j, p = atom 0 i j ∧ Atomic.Node r 0 x (D.label i) (D.label j)) ∨
  (∃ i j, p = atom 1 i j ∧ Atomic.Node r 1 x (D.label i) (D.label j)) ∨
  (∃ i, p = negCode i ∧ Atomic.Tagged r 2 x (D.value t i)) ∨
  (∃ i j, p = atom 3 i j ∧ Atomic.Node r 3 x (D.value t i) (D.value t j)) ∨
  (∃ i j, p = atom 4 i j ∧ Atomic.Node r 4 x (D.label i) (D.value t j))

theorem shapeDef : Definable₃ (fun p t x => D.Shape p t (D.read x)) := by
  have a (k : Nat) (x y z : X) : Atomic.Node r k x y z ↔ ∃ i j,
      y = D.read i ∧ z = D.read j ∧ Atomic.Node r k x (D.read i) (D.read j) := by
    constructor
    · intro h
      exact ⟨D.quote y,D.quote z,(D.read_quote y).symm,(D.read_quote z).symm,
        by rwa [D.read_quote,D.read_quote]⟩
    rintro ⟨i,j,rfl,rfl,h⟩
    exact h
  have b (x y : X) : Atomic.Tagged r 2 x y ↔
      ∃ i, y = D.read i ∧ Atomic.Tagged r 2 x (D.read i) := by
    constructor
    · intro h
      exact ⟨D.quote y,(D.read_quote y).symm,by rwa [D.read_quote]⟩
    rintro ⟨i,rfl,h⟩
    exact h
  unfold Definable₃ Shape
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    conv => arg 1; ext e; rw [a]
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ D.labelDef (dt_var 3) (dt_var 1))
      (dp_and (app₂ D.labelDef (dt_var 2) (dt_var 0))
        (app₃ (D.nodeDef 0) (dt_var 6) (dt_var 1) (dt_var 0)))
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    conv => arg 1; ext e; rw [a]
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ D.labelDef (dt_var 3) (dt_var 1))
      (dp_and (app₂ D.labelDef (dt_var 2) (dt_var 0))
        (app₃ (D.nodeDef 1) (dt_var 6) (dt_var 1) (dt_var 0)))
  apply dp_or
  · apply dp_ex
    apply dp_and
    · unfold negCode
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    conv => arg 1; ext e; rw [b]
    apply dp_ex
    exact dp_and (app₃ D.lookupDef (dt_var 3) (dt_var 1) (dt_var 0))
      (app₂ (D.tagDef 2) (dt_var 4) (dt_var 0))
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    conv => arg 1; ext e; rw [a]
    apply dp_ex
    apply dp_ex
    exact dp_and (app₃ D.lookupDef (dt_var 5) (dt_var 3) (dt_var 1))
      (dp_and (app₃ D.lookupDef (dt_var 5) (dt_var 2) (dt_var 0))
        (app₃ (D.nodeDef 3) (dt_var 6) (dt_var 1) (dt_var 0)))
  apply dp_ex
  apply dp_ex
  apply dp_and
  · unfold atom
    apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
  conv => arg 1; ext e; rw [a]
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ D.labelDef (dt_var 3) (dt_var 1))
    (dp_and (app₃ D.lookupDef (dt_var 5) (dt_var 2) (dt_var 0))
      (app₃ (D.nodeDef 4) (dt_var 6) (dt_var 1) (dt_var 0)))

def Grow (p t u : M) :=
  ((∃ x, D.Shape p t x) → D.Shape p t (D.value u p)) ∧
    ∀ i, lt i p → D.value u i = D.value t i

theorem growDef : Definable₃ D.Grow := by
  have eq (p t u : M) : D.Shape p t (D.value u p) ↔
      ∃ x, D.value u p = D.read x ∧ D.Shape p t (D.read x) := by
    constructor
    · intro h
      exact ⟨D.quote _,(D.read_quote _).symm,by rwa [D.read_quote]⟩
    rintro ⟨x,e,h⟩
    rwa [e]
  simp only [Definable₃,Grow,D.exRead,eq]
  apply dp_and
  · apply dp_imp
    · apply dp_ex
      exact app₃ D.shapeDef (dt_var 1) (dt_var 2) (dt_var 0)
    apply dp_ex
    exact dp_and (app₃ D.lookupDef (dt_var 3) (dt_var 1) (dt_var 0))
      (app₃ D.shapeDef (dt_var 1) (dt_var 2) (dt_var 0))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 1))
    (D.dpSame (dt_var 3) (dt_var 2) (dt_var 0) (dt_var 0))

theorem growTotal (p t : M) : ∃ u, D.Grow p t u := by
  by_cases h : ∃ x, D.Shape p t x
  · obtain ⟨x,g⟩ := h
    refine ⟨D.put t p x,fun _ => by rwa [D.here],?_⟩
    intro i low
    apply D.other
    intro e
    rw [e] at low
    exact lt_irrefl _ low
  exact ⟨t,fun e => (h e).elim,fun _ _ => rfl⟩

noncomputable def book : Sequence M := sequence D.Grow D.growDef D.growTotal (num 0)
noncomputable def tree (p : M) := D.value (D.book.atStep (S p)) p

theorem grew (p : M) : D.Grow p (D.book.atStep p) (D.book.atStep (S p)) :=
  D.book.next p

theorem treeDef : Definable₂ (fun p x => D.tree p = D.read x) := by
  have eq (p x : M) : D.tree p = D.read x ↔
      ∃ t, D.book.atStep (S p) = t ∧ D.value t p = D.read x := by
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨t,e,h⟩ => by subst t; exact h⟩
  simp only [Definable₂,eq]
  apply dp_ex
  apply dp_and
  · unfold S
    apply app₂ D.book.defined <;> definable
  exact app₃ D.lookupDef (dt_var 0) (dt_var 1) (dt_var 2)

#print axioms treeDef
end LTF.CHOICE.TapeModel.Data
