import LTF.CHOICE.TapeTree

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)
open Diagonal (atom)
open Choice (negCode)
open RawTree
variable {i j n p t u : M}

theorem older (h : lt i n) : D.value (D.book.atStep n) i = D.tree i := by
  let P := fun n => lt i n → D.value (D.book.atStep n) i = D.tree i
  have d : Definable P := by
    have e (n : M) : P n ↔ lt i n → ∃ t x, D.book.atStep n = t ∧
        D.value t i = D.read x ∧ D.tree i = D.read x := by
      constructor
      · intro h l
        exact ⟨_,D.quote _,rfl,(h l).trans (D.read_quote _).symm,(D.read_quote _).symm⟩
      intro f l
      obtain ⟨t,x,g,a,b⟩ := f l
      subst t
      exact a.trans b.symm
    simp only [Definable,e]
    apply dp_imp (dp_lt (dt_const i) (dt_var 0))
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ (R := fun i j : M => D.book.atStep i = j) D.book.defined (dt_var 2) (dt_var 1))
      (dp_and (app₃ D.lookupDef (dt_var 1) (dt_const i) (dt_var 0))
        (app₂ D.treeDef (dt_const i) (dt_var 0)))
  suffices P n from this h
  apply induction_on n d
  · exact fun l => (not_lt_zero _ l).elim
  intro n ih l
  rcases lt_succ.mp l with m | rfl
  · exact ((D.grew n).2 i m).trans (ih m)
  exact rfl

theorem lowerLeft (k : Nat) (i j : M) : lt i (atom k i j) :=
  RawFold.leftSmall (atomNe k i j) (atomLeft k i j)
theorem lowerRight (k : Nat) (i j : M) : lt j (atom k i j) :=
  RawFold.rightSmall (atomNe k i j) (atomRight k i j)
theorem lowerNeg (i : M) : lt i (negCode i) :=
  RawFold.leftSmall (negNe i) (negLeft i)

private theorem peq {a b x y : M} : pair a b = pair x y ↔ a = x ∧ b = y :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem realize {P : X → Prop} (p : M) (h : ∃ x, P x)
    (g : ∀ x, D.Shape p (D.book.atStep p) x ↔ P x) : P (D.tree p) := by
  obtain ⟨x,a⟩ := h
  exact (g _).mp ((D.grew p).1 ⟨x,(g _).mpr a⟩)

theorem treeEq (i j : M) :
    Atomic.Node r 0 (D.tree (atom 0 i j)) (D.label i) (D.label j) := by
  apply D.realize (P := fun z => Atomic.Node r 0 z (D.label i) (D.label j))
    (atom 0 i j) (D.node 0 _ _)
  intro z
  simp [Shape,atom,negCode,peq,and_assoc,num_inj]

theorem treeMem (i j : M) :
    Atomic.Node r 1 (D.tree (atom 1 i j)) (D.label i) (D.label j) := by
  apply D.realize (P := fun z => Atomic.Node r 1 z (D.label i) (D.label j))
    (atom 1 i j) (D.node 1 _ _)
  intro z
  simp [Shape,atom,negCode,peq,and_assoc,num_inj]

theorem treeNeg (i : M) :
    Atomic.Tagged r 2 (D.tree (negCode i)) (D.tree i) := by
  apply D.realize (P := fun z => Atomic.Tagged r 2 z (D.tree i))
    (negCode i) (D.tag 2 _)
  intro z
  have l := D.older (lowerNeg i)
  unfold negCode at l
  simp [Shape,atom,negCode,peq,and_assoc,num_inj,l]

theorem treeImp (i j : M) :
    Atomic.Node r 3 (D.tree (atom 3 i j)) (D.tree i) (D.tree j) := by
  apply D.realize (P := fun z => Atomic.Node r 3 z (D.tree i) (D.tree j))
    (atom 3 i j) (D.node 3 _ _)
  intro z
  have l := D.older (lowerLeft 3 i j)
  have m := D.older (lowerRight 3 i j)
  unfold atom at l m
  simp [Shape,atom,negCode,peq,and_assoc,num_inj,l,m]

theorem treeAll (i j : M) :
    Atomic.Node r 4 (D.tree (atom 4 i j)) (D.label i) (D.tree j) := by
  apply D.realize (P := fun z => Atomic.Node r 4 z (D.label i) (D.tree j))
    (atom 4 i j) (D.node 4 _ _)
  intro z
  have m := D.older (lowerRight 4 i j)
  unfold atom at m
  simp [Shape,atom,negCode,peq,and_assoc,num_inj,m]

#print axioms treeAll
end LTF.CHOICE.TapeModel.Data
