import LTF.CHOICE.CollapseLeft

/-! Only finitely many elementary transfers enter the jump.
The graph on each range is separate from this logical input. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc move : X → Y}
  {d δ K : X}

structure Shift (r : X → X → Prop) (s : Y → Y → Prop) (inc move : X → Y)
    (d δ : X) : Prop where
  initial : Initial r s inc
  fix : ∀ x, r x δ → move x = inc x
  large : s (inc δ) (move δ)
  edge : ∀ x y, r x y → s (move x) (move y)
  entry : ∀ f i x, Reads r f i x → Reads s (move f) (move i) (move x)
  map : ∀ f i K, MapsTo r f i K → MapsTo s (move f) (move i) (move K)
  send : ∀ a f, r a δ → Cofinal r f a δ → Cofinal s (move f) (move a) (move δ)
  reflect : ∀ K A, (∃ h, Solution s (move d) (move K) (Reads s (move A)) h) →
    ∃ f, Solution r d K (Reads r A) f

def Recovers (r : X → X → Prop) (s : Y → Y → Prop) (inc : X → Y) (d : X) :=
  ∀ i, r i d → ∀ K t, MapsTo s t (inc i) (inc K) → ∃ u, MapsTo r u i K ∧ inc u = t

theorem Shift.critical (j : Shift r s inc move d δ) (h : SmallSide r d δ) :
    Critical r s inc move δ := by
  refine ⟨h.limit,initialOrdinal j.initial δ h.limit.1,j.large,
    fun i => (j.initial.edge i δ).mp,?_,?_,j.send⟩
  · intro a ma y
    rw [j.fix a ma]
    exact (initialTrace j.initial a y).mp
  intro f i x mi mx e
  rw [← j.fix i mi,← j.fix x mx]
  exact j.entry f i x e

theorem Shift.passage (j : Shift r s inc move d δ) (h : SmallSide r d δ)
    (short : Recovers r s inc d)
    (graph : ∃ g, MapsTo s g (inc K) (move K) ∧ ∀ x, r x K → Reads s g (inc x) (move x)) :
    Passage r s inc move d K := by
  refine ⟨initialTrace j.initial d,fun i _ k => (initialTrace j.initial i k).mp,
    initialTrace j.initial K,fun _ _ _ => oldRead j.initial,?_,?_,j.fix d h.below,
    j.entry,fun f i => j.map f i K,graph⟩
  · exact fun i mi => short i mi K
  exact fun i mi => j.fix i (h.limit.1.1 d h.below i mi)

#print axioms Shift.passage
end LTF.CHOICE.Collapse
