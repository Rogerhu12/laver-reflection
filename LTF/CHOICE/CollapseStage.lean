import LTF.CHOICE.CollapseNames

/-! Applying the product decomposition to the local jump. All
remaining logical transfers are statements about the lifted map,
independent of the comparison of the two quotient presentations. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {P Q T : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (f : Factors P Q T) (C : Q.Context (f.projection.project H)) (B : Base r) (E : P.Context H)
  {inc : Y → C.Universe} {move : Y → E.Universe} {a δ : Y}
  {d A V K L v : X} {k m : Z → X} {read : Z → Y}

structure Transfer (s : Y → Y → Prop) (inc : Y → C.Universe) (move : Y → E.Universe)
    (a δ : Y) : Prop where
  fixed : ∀ x, s x δ → ∃ u, inc x = C.check B u ∧ move x = E.check B u
  large : ∃ u, inc δ = C.check B u ∧ E.mem (E.check B u) (move δ)
  edge : ∀ x y, s x y → E.mem (move x) (move y)
  entry : ∀ h x y, Reads s h x y → Reads E.mem (move h) (move x) (move y)
  map : ∀ h x U, MapsTo s h x U → MapsTo E.mem (move h) (move x) (move U)
  send : ∀ b h, s b δ → Cofinal s h b δ → Cofinal E.mem (move h) (move b) (move δ)
  reflect : ∀ U R, (∃ h, Solution E.mem (move a) (move U) (Reads E.mem (move R)) h) →
    ∃ h, Solution s a U (Reads s R) h

theorem Transfer.shift (j : Transfer f C B E s inc move a δ)
    (J : Initial s C.mem inc) {i : C.Universe → E.Universe}
    (N : Initial C.mem E.mem i) (old : ∀ x, i (C.check B x) = E.check B x) :
    Shift s E.mem (fun y => i (inc y)) move a δ := by
  refine ⟨composite J N,?_,?_,j.edge,j.entry,j.map,j.send,j.reflect⟩
  · intro x mx
    obtain ⟨u,l,h⟩ := j.fixed x mx
    rw [l,old,h]
  obtain ⟨u,l,h⟩ := j.large
  rw [l,old]
  exact h

theorem jumpStage (lit : Literal f) (reg : Regular r d) (dc : BelowDC r d)
    (big : Presents r d K L P) (keys : Product r d v K)
    (left : Presents r d A L Q) (right : Presents r d V L T)
    (S : Sets s) (small : SmallSide s a δ) (J : Initial s C.mem inc)
    (cut : ∀ w, Slice s (fun z => C.mem (inc z) w)) (eq : inc a = C.check B d)
    (D : Base t) (I : Initial t r k) (old : ∃ U, k U = Q.base)
    (cover : Covers s t read) (cols : ColumnBounds t r k d v L)
    (graph : Restricted t r k m)
    (first : ∀ z, C.eval (k z) = inc (read z)) (second : ∀ z, E.eval (m z) = move (read z))
    (j : Transfer f C B E s inc move a δ) : Regular s δ ∧ BelowDC s δ := by
  obtain ⟨i,N,check,clean,short⟩ := f.literalRecovery C B E lit S J cut eq reg dc left right
  have same : i (inc a) = E.check B d := (congrArg i eq).trans (check d)
  exact E.collapseJump B big reg keys S small (Transfer.shift f C B E j J N check) same short
    (rangeNames C E B D I J N old cover cols graph first second clean)

#print axioms jumpStage
end LTF.CHOICE.Collapse
