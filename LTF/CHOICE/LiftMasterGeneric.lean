import LTF.CHOICE.LiftMaster

/-! Padding a final master into the total iteration. A definable
generic through that condition carries the prescribed inclusion, and
all its projected filters have definable arithmetic traces. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
section
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

theorem masterProject (ab : r a.val b.val) {φ : (F.side a).Cond → (F.side b).Cond}
    {q : (F.side b).Cond} (aligned : Aligned (F.between limits ab) φ q)
    {G : L.Cond → Prop} (J : L.Context G) (hit : G (F.padAt limits b q)) :
    ∀ x, (F.atCut limits a).project G x → (F.atCut limits b).project G (φ x) := by
  have upper : (F.atCut limits b).project G q := by
    refine ⟨F.padAt limits b q,hit,?_⟩
    change (F.side b).order.le (F.toFamily.cut b ((F.starter limits).pad b q)) q
    rw [(F.starter limits).cutPad]
    exact (F.side b).order.refl _
  obtain ⟨_,e⟩ := F.atStored limits b
  have sat := groundSaturated (groundProject J.gen J.sep e) J.sep
  intro x m
  rw [F.betweenProject limits ab G] at m
  exact aligned.includes sat upper m

end
open LTF.A.Model LTF.DESCENT

section
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
  {P L : Poset w.mem} {D : Policy P} {A : Parameters X}
  {levels f t s : X} {B : Segment D A levels f t L} {N : Network P}
  {a b : Sites w.mem D.tail}
  (F : B.Frame N s) (limits : ∀ θ, w.mem θ D.direct → Limit w.mem θ)

theorem masterGeneric (S : Base w.mem) (ab : w.mem a.val b.val)
    {φ : (F.side a).Cond → (F.side b).Cond} {q : (F.side b).Cond}
    (aligned : Aligned (F.between limits ab) φ q) :
    ∃ G, L.Context G ∧ Definable (Trace w G) ∧
      (∀ i, Definable (Trace w ((F.atCut limits i).project G))) ∧
      ∀ x, (F.atCut limits a).project G x → (F.atCut limits b).project G (φ x) := by
  obtain ⟨G,h,k,d⟩ := GroundCode.through w L (F.padAt limits b q)
  let J : L.Context G := ⟨S.rows,S.sep,h⟩
  have tr := traceDef (w := w) (Q := L) (G := G) (F.padAt limits b q) d
  refine ⟨G,J,tr,?_,F.masterProject limits ab aligned J k⟩
  intro i
  obtain ⟨_,e⟩ := F.atStored limits i
  exact traceProjectDef (w := w) (π := F.atCut limits i) (G := G) e tr

end
#print axioms masterGeneric
end LTF.CHOICE.Lift.Iteration.Segment.Frame
