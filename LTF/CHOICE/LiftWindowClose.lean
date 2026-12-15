import LTF.CHOICE.LiftWindowAccept

/-! Closure of each quotient of the concrete iteration. At a direct
cut it suffices to bound the *lower* forcing and the sequence length.
No wellordering of the set of upper conditions is used. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}

namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)

structure Size (S : Base r) (μ : X) (i : Sites r D.tail) where
  d : X
  k : X
  l : X
  pool : X
  params : Params A r i.val d k l
  names : ∀ x, Reads r levels i.val x ↔ x = pool
  regular : ∀ {J : (F.side i).Cond → Prop} (E : (F.side i).Context J),
    Collapse.Regular E.mem (E.eval d)
  large : ∀ {J : (F.side i).Cond → Prop} (E : (F.side i).Context J),
    E.mem (E.check S μ) (E.eval d)

structure Bounds (S : Base r) (a : Sites r D.tail) (μ : X) : Prop where
  ord : Ordinal r μ
  reg : ∀ b, r b D.direct → r a.val b →
    Collapse.RegularOn r (F.side a).base b ∧ Collapse.RegularOn r μ b
  size : ∀ i : Sites r D.tail, ¬ r i.val a.val → Nonempty (F.Size S μ i)

theorem fuses (h : F.Bounds S a μ) : Fuses (F.atCut limits a) μ := by
  intro W
  obtain ⟨u,w⟩ := window a S
  obtain ⟨image,code⟩ := W.code S
  obtain ⟨M,eq,route⟩ := F.previousRoute limits w image
  have g : W.Codes M.image := by rw [eq]; exact code
  let T := F.interval limits w route S
  let m := fun i : Sites r u => Classical.choice (h.size (w.site i) ((w _).mp i.property).2)
  let c : ∀ i, T.Slot S A μ i := fun i => {
    d := (m i).d
    k := (m i).k
    w := (m i).l
    level := (m i).pool
    params := (m i).params
    regular := fun {_} E => (m i).regular E
    large := fun {_} E => (m i).large E
    legal := by
      intro J E x n b
      exact ((B.recipe.label (F.reports (w.site i)) (m i).params (m i).names).mp
        (((B.good x).2.2 _ _ (w.site i).property b).2)).2 E }
  have lv (i : Sites r u) (y : X) : Reads r levels i.val y ↔ y = (c i).level := (m i).names y
  exact T.lower (F.intervalRules limits w route S) (F.admitWindow limits w route c lv h.reg) g h.ord

theorem quotientClosed {d : X} (ord : Ordinal r d) (h : ∀ μ, r μ d → F.Bounds S a μ)
    {H : (F.side a).Cond → Prop} {C : (F.side a).Context H}
    (R : Residual (F.atCut limits a) C S) :
    ∀ i, C.mem i (C.check S d) → Collapse.ClosedThrough R.tail i := by
  obtain ⟨c,e⟩ := F.atStored limits a
  exact R.closed e ord (fun μ m => F.fuses limits (h μ m))

end Frame
#print axioms Frame.quotientClosed
end LTF.CHOICE.Lift.Iteration.Segment
