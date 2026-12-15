import LTF.CHOICE.TapeFixedRead

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M} {k : T}

def HasChoice (r : X → X → Prop) :=
  ∀ a, (∀ x, r x a → ¬ G.EmptyAt r x) →
    ∃ f, H6.FiniteGraph.FunctionOn r f a ∧ ∀ x, r x a → ∃ y, r y x ∧ G.Reads r f x y

theorem hasChoiceAt : Real w e k Transfer.choiceZ (HasChoice w.mem) := by
  unfold Transfer.choiceZ HasChoice
  apply allNames
  intro a A
  apply Real.imp
  · apply allMembers A
    exact fun _ V => (empty V).neg
  apply pick
  intro f F
  apply Real.both (graph F (A.up f))
  apply allMembers (A.up f)
  intro x U
  apply pickMember U
  exact fun y V => atEntry ((F.up x).up y) (U.up y) V

theorem hasChoice {r : X → X → Prop} (B : Base r)
    (well : ∀ x, ∃ W, Collapse.WellOrdered r x W) : HasChoice r := by
  intro a h
  obtain ⟨K,k⟩ := B.union a
  obtain ⟨W,o⟩ := well K
  let R := fun x y => r y x
  have d : Collapse.Formula r R := fun x y => .mem y x
  have all : ∀ x, r x a → ∃ y, r y K ∧ Collapse.Select r K W R x y := by
    intro x m
    apply o.pick B.toSets d
    apply Classical.byContradiction
    intro no
    exact h x m (fun y g => no ⟨y,(k y).mpr ⟨x,m,g⟩,g⟩)
  obtain ⟨f,b,g⟩ := B.toSets.collect (Collapse.selectFormula d K W) all
    (fun x _ y z _ _ => o.det R x y z)
  refine ⟨f,((TOP2.mapsTo_iff ..).mp b).1,?_⟩
  intro x m
  obtain ⟨y,l,t⟩ := all x m
  exact ⟨y,t.2.1,(g x y).mpr ⟨m,l,t⟩⟩

theorem choiceValid (B : Base w.mem) (well : ∀ x, ∃ W, Collapse.WellOrdered w.mem x W) :
    w.Valid Tape.choiceCode :=
  fun e => Iff.mpr (hasChoiceAt (w := w) (e := e) (k := N 0)) (hasChoice B well)

#print axioms choiceValid
end LTF.CHOICE.Scheme
