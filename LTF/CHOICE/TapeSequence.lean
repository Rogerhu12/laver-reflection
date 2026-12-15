import LTF.CHOICE.TapeSyntaxDef
import LTF.CHOICE.Chain

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

structure Sequence (M : Type) [Ops M] where
  atStep : M → M
  initial : M
  start : atStep (num 0) = initial
  step : M → M → M → Prop
  next : ∀ i, step i (atStep i) (atStep (S i))
  defined : Definable₂ (fun i j => atStep i = j)

noncomputable def sequence (R : M → M → M → Prop) (d : Definable₃ R)
    (total : ∀ i x, ∃ y, R i x y) (a : M) : Sequence M := by
  let f (i : M) := Classical.choose (Chain.total d total a i)
  have h (i : M) : Chain.Term R a i (f i) := Classical.choose_spec (Chain.total d total a i)
  refine ⟨f,a,Chain.initial (h _),R,?_,?_⟩
  · intro i
    obtain ⟨x,g,l⟩ := Chain.next.mp (h (S i))
    rw [Chain.single d g (h i)] at l
    exact l.1
  have eq (i j : M) : f i = j ↔ Chain.Term R a i j :=
    ⟨fun e => e ▸ h i,fun t => Chain.single d (h i) t⟩
  simp only [Definable₂,eq]
  exact Chain.termDef d a

include D in
theorem empty : ∃ x, G.EmptyAt r x := by
  obtain ⟨z,h⟩ := D.base.sep _ (.neg (.eq .root .root)) D.omega
  exact ⟨z,fun i m => ((h i).mp m).2 rfl⟩

def advance (_ i j : M) := B.IsSucc r (D.read i) (D.read j)

theorem advanceDef : Definable₃ D.advance := by
  have h := D.portsDef (n := 1) (B.ArithGraph.successor (m := 2) 0 1).body
  simp only [B.ArithGraph.holds_successor] at h
  have d : Definable₂ (fun i j => B.IsSucc r (D.read i) (D.read j)) := h
  exact app₂ d (dt_var (1 : Fin 3)) (dt_var 2)

theorem advanceTotal (i j : M) : ∃ k, D.advance i j k := by
  obtain ⟨x,h⟩ := TOP3.Critical.adjoin D.base.rows (D.read j) (D.read j)
  exact ⟨D.quote x,by unfold advance; rwa [D.read_quote]⟩

noncomputable def digits : Sequence M :=
  sequence D.advance D.advanceDef D.advanceTotal (D.quote (Classical.choose D.empty))

noncomputable def label (i : M) := D.read (D.digits.atStep i)

theorem labelDef : Definable₂ (fun i j => D.label i = D.read j) := by
  have eq (i j : M) : D.label i = D.read j ↔
      ∃ u, D.digits.atStep i = u ∧ D.read u = D.read j := by
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,e,h⟩ => by subst_vars; exact h⟩
  simp only [Definable₂,eq]
  apply dp_ex
  exact dp_and (app₂ (R := fun i j : M => D.digits.atStep i = j) D.digits.defined (dt_var 1) (dt_var 0))
    (app₂ D.equality (dt_var 0) (dt_var 2))

theorem zeroLabel : G.EmptyAt r (D.label (num 0)) := by
  rw [label,D.digits.start]
  change G.EmptyAt r (D.read (D.quote (Classical.choose D.empty)))
  rw [D.read_quote]
  exact Classical.choose_spec D.empty

theorem nextLabel (i : M) : B.IsSucc r (D.label i) (D.label (S i)) :=
  D.digits.next i

theorem stdLabel (i : Nat) : B.IsNum r i (D.label (num i)) := by
  induction i with
  | zero => exact D.zeroLabel
  | succ i ih => rw [numeral]; exact ⟨_,ih,D.nextLabel _⟩

theorem naturalLabel (i : M) : r (D.label i) D.omega := by
  let P := fun n => r (D.label n) D.omega
  have d : Definable P := by
    have eq (n : M) : P n ↔ ∃ j, D.digits.atStep n = j ∧ r (D.read j) D.omega :=
      ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,e,h⟩ => by subst_vars; exact h⟩
    simp only [Definable,eq]
    apply dp_ex
    apply dp_and (app₂ (R := fun i j : M => D.digits.atStep i = j) D.digits.defined (dt_var 1) (dt_var 0))
    have edge := app₂ D.edge (dt_var (0 : Fin 2)) (dt_const (D.quote D.omega))
    rwa [D.read_quote] at edge
  apply induction_on i d
  · exact (D.natural _).mpr ((TOP3.Critical.natural _).mpr (fun _ z _ => z _ D.zeroLabel))
  intro n h
  exact (D.natural _).mpr ((TOP3.Critical.natural _).mpr (fun t z s =>
    s _ ((TOP3.Critical.natural _).mp ((D.natural _).mp h) t z s) _ (D.nextLabel n)))

#print axioms naturalLabel
end LTF.CHOICE.TapeModel.Data
