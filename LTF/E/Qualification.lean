import LTF.E.SyncHorizon
import LTF.E.Fresh
import LTF.E.BitConflicts

/-! Two fresh queries after a fixed old source. The cell relation is
a separate parameter. The record is computed independently of all
future inputs and all later synchronization steps. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e g j k len P : Nat} {B U F V W Y C : Col} {T Z : Nat → Col}
    {D X : Type} {d : Source D} {x y : X} {p : D}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop} {A : Two (M.prod (L.prod L)) r}
    {range : Source D → X → X → Prop}

def RangeSafe (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (b : Nat) (cut : X → Nat) (range : Source D → X → X → Prop) : Prop :=
  ∀ {d t x y}, Source.Valid M b d → d.PO b < t → t < s → L.ok t x → L.ok t y →
    range d x y → cut x < d.c ∧ cut y < d.c ∧ act s d.P (cut x) < d.c

/-- The same pair of bit tests is used throughout the chain. -/
def Full (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b g : Nat)
    (low : X → Col → Prop) (range : Source D → X → X → Prop)
    (A : Two (M.prod (L.prod L)) r) (d : Source D) (C W : Col) : Prop :=
  Qualified M b (D1 M L b (distance g) low range A.pos A.neg)
    (D2 M L b (distance g) low range A.pos A.neg) d C W

theorem Horizon.qualify (h : Horizon M b g d U T F V Z)
    (c : Guards M L b r e g elig low cut pre A) (ep : elig d.p d.O)
    (rb : RangeBack M L b range) (rs : RangeSafe M L b cut range)
    (hH : 6 ≤ H) (fa : Front s (B H+1) 5 C) (hc : C 0 = d.c)
    (ha : C 5 < d.O 0) (ec : Eligible s C d.O)
    (w : Edge s H (Z (g+2)) W) (y : Edge s H W Y) :
    Full M L b g low range A d C Y := by
  have a := h.part
  have old := ((a.old.trans a.gap).trans h.span).trans w
  have ow := old.before (Nat.zero_le _) (Nat.zero_le _)
  have fw := frontOf (a.base.trans old)
  have sw := ((a.gap.trans h.span).trans w).before (Nat.le_of_lt a.height) (Nat.zero_le _)
  have inputs {j : Nat} (hj : Row s (B H+1) j) (hz : act s j (Z (g+2) H) < s)
      {x y : X} (hx : L.ok (act s j (U 0)) x) (hy : L.ok (act s j (U 0)) y)
      (lx : low x (image s j U)) (ly : low y (image s j U)) (ran : range (d.shift M j) x y) :
      Inputs L low cut (d.shift M j) (image s j U) x y := by
    have q := (h.map hj hz).part
    obtain ⟨cx,cy,px⟩ := rs q.source q.gap₀ (q.step.src.lt (Nat.zero_le _)) hx hy ran
    exact ⟨hx,hy,lx,ly,cx,cy,px⟩
  have m : L0 M L b (distance g) low range A.pos A.neg d W := by
    apply L0_fresh a.source rb c.inputs a.gap₀ h.span w (by omega)
    intro j hj hz x y hx hy lx ly ran
    exact (h.fresh c ep hj hz (inputs hj hz hx hy lx ly ran)).1
  have n : D2 M L b (distance g) low range A.pos A.neg d W := by
    apply D2_fresh a.source rb c.inputs a.gap₀ h.span w (by omega)
    intro j hj hz x y hx hy lx ly ran
    exact (h.fresh c ep hj hz (inputs hj hz hx hy lx ly ran)).2
  exact StorageTest.qualify (D1_test c.inputs rb) (D2_test c.inputs rb) L0_move
    a.source fa hc (Nat.lt_trans ha ow) fw hH sw (ec.edge fa.toGood ha hH old) y m n

/-- The fixed origin qualifies by column 2 + (17*g+24) and remains
qualified. No particular x or y is a premise. -/
theorem sync_full (sy : Sync s H len B P T) (hp : M.ok (T 0 0) p)
    (gr : Guards M L b r e g elig low cut pre A) (ep : elig p (T 0))
    (rb : RangeBack M L b range) (rs : RangeSafe M L b cut range)
    (hb : 2 ≤ b) (hH : 6 ≤ H) (fa : Front s (B H+1) 5 C)
    (ha : C 5 < T 0 0) (ec : Eligible s C (T 0))
    (hk : qualifiedIndex 2 g ≤ k) (kl : k ≤ len) :
    Full M L b g low range A (origin T P p (C 0)) C (T k) := by
  have hc := Nat.lt_of_le_of_lt (fa.mono (Nat.zero_le _) (Nat.le_refl _)) ha
  obtain ⟨h,w,y⟩ := syncQualification sy hp hc hb gr.bh (Nat.le_refl 2) (Nat.le_trans hk kl)
  have f := h.qualify gr ep rb rs hH fa rfl ha ec w y
  rcases Nat.lt_or_eq_of_le hk with lt | eq
  · have z := (h.span.trans w).trans y
    have hs := (h.part.gap.trans z).before (Nat.le_of_lt gr.bh) (Nat.zero_le _)
    have os := ((h.part.old.trans h.part.gap).trans z).before (Nat.zero_le _) (Nat.zero_le _)
    exact Qualified.edge f (D1_test gr.inputs rb) h.part.source fa (Nat.lt_trans ha os)
      (frontOf (sy.usable _ (Nat.le_trans (Nat.le_of_lt lt) kl))) hH hs
      (Edge.along sy.edges lt kl)
  · rw [← eq]; exact f

end LTF.E
