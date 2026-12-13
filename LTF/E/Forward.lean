import LTF.E.Rows
import LTF.E.Geometry
import LTF.E.Tests

/-! Forward transport through a synchronized edge. -/

namespace LTF.E
open Laver Laver.Columns

variable {s h H b N r : Nat} {X D : Type} {L : Slots s h X} {M : Slots s h D}
  {cut : X → Nat} {pre : Nat → X → X → Prop} {B : D × X × X → Col → Prop}
  {O PO U F V : Col} {T : Nat → Col} {P Q l : Nat} {x y : X} {p : D}

/-- Ordinary two-input monotonicity at one prefix. -/
def InputMono (M : Slots s h D) (L : Slots s h X) (r : Nat)
    (pre : Nat → X → X → Prop) (B : D × X × X → Col → Prop) : Prop :=
  ∀ {T p x y x' y'}, Front s h r T → M.ok (T 0) p →
    L.ok (T 0) x → L.ok (T 0) y → L.ok (T 0) x' → L.ok (T 0) y' →
    pre (T 0) x x' → pre (T 0) y y' → B (p,x,y) T → B (p,x',y') T

/-- At the first moved prefix the first input is bounded by the lifted
row applied directly to the new label. -/
theorem SlotOrder.liftInput {t u v : Nat} (o : SlotOrder L cut pre)
    (hx : L.ok u x) (hh : h ≤ s) (hp : Row s h P) (hq : Row s h Q)
    (hf : Fix s Q (cut x + 1)) (hu : u ≤ s) (ht : t < s)
    (hut : act s P u = t) (hvt : act s Q t = v) (hv : v < s) :
    pre v (L.push Q v (L.push P t x)) (L.push (table s Q P) v x) := by
  have hut' : u ≤ t := Nat.le_trans (act_ge hu P) (Nat.le_of_eq hut)
  have hqu : act s Q u ≤ v := Nat.le_trans (act_mono hut') (Nat.le_of_eq hvt)
  have hus := Nat.lt_of_le_of_lt hqu hv
  have hj := hq.lift hp hh
  have hjv : act s (table s Q P) (act s Q u) ≤ v := by
    rw [act_intertwine, hut, hvt]
    exact Nat.le_refl _
  have hm := o.mono (L.valid hx hq (Nat.le_refl _) hus)
    (L.extOk hx hh (act_ge hu Q) hus) (o.back hx hq hf (Nat.le_refl _) hus) hj hjv hv
  rwa [L.intertwine hx hh hq hp (Nat.le_refl _) hus (Nat.le_of_eq hut) ht hjv
    (Nat.le_of_eq hvt) hv, L.afterExt hx hh (act_ge hu Q) hus hj hjv hv] at hm

/-- The second lift sees an extension at the new input time. -/
theorem Slots.liftFixed {u f v z j a : Nat} (L : Slots s h X) (hx : L.ok u x)
    (hh : h ≤ s) (hj : Row s h j) (hl : Row s h l) (hf : Fix s l f)
    (huf : u ≤ f) (hfs : f < s) (hfv : act s j f ≤ v) (hvs : v < s)
    (hla : act s l f = a) (has : a < s) (hlz : act s l v ≤ z) (hzs : z < s) :
    L.push l z (L.push j v x) = L.push (table s l j) z (L.push 0 a x) := by
  have hlt : act s (table s l j) a ≤ z := by
    rw [← hla, act_intertwine]
    exact Nat.le_trans (act_mono hfv) hlz
  have hla' := Nat.le_of_eq hla
  have hf' := L.extOk hx hh huf hfs
  have hfa := Nat.le_trans (act_ge (Nat.le_of_lt hfs) l) hla'
  have h := L.intertwine hf' hh hl hj hla' has hfv hvs hlt hlz hzs
  rw [L.fixed hf' hl hf hla' has,
    L.afterExt hx hh huf hfs hj hfv hvs,
    L.afterExt hx hh huf hfs (Row.id hh)
      (by rw [act_zero (Nat.le_of_lt hfs)]; exact hfa) has] at h
  exact h.symm

/-- Transport the actual guard, with all three arguments calculated from
their original times. The inputs may be arbitrary labels at U. -/
theorem Forward.guard (g : Forward s H b N O PO U T F V P Q l)
    (old : Edge s H O PO) (gap : Edge s H PO U) (step : Edge s H U (T 0))
    (late : Edge s H (T 0) F) (next : Edge s H F V)
    (hbase : h ≤ O 0) (hP : Row s h P) (hnow : act s P (U 0) = T 0 0)
    (hr : r ≤ H) (o : SlotOrder L cut pre)
    (test : Test (M.prod (L.prod L)) r B) (mono : InputMono M L r pre B)
    (hp : M.ok (O 0) p) (hx : L.ok (U 0) x) (hy : L.ok (U 0) y)
    (hcx : cut x < O 0) (hcy : cut y < O 0)
    (hB : B (M.push 0 (T 0 0) p, L.push P (T 0 0) x, L.push 0 (T 0 0) y) (T 0)) :
    let z := act s (comp s l Q) (T 0 0)
    B (M.push (comp s l Q) z p,
      L.push (table s (comp s l Q) P) z (L.push 0 (V 0) x),
      L.push 0 z y) (image s (comp s l Q) (T 0)) := by
  have hot := Nat.le_of_lt (((old.trans gap).trans step).before (Nat.zero_le _) (Nat.zero_le _))
  have hut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have htf := Nat.le_of_lt (late.before (Nat.zero_le _) (Nat.zero_le _))
  have huf := Nat.le_trans hut htf
  have hfs := late.dst.lt (Nat.zero_le _)
  have hvs := next.dst.lt (Nat.zero_le _)
  have hus := step.src.lt (Nat.zero_le _)
  have hts := step.dst.lt (Nat.zero_le _)
  have hh := Nat.le_trans hbase (Nat.le_of_lt (old.src.lt (Nat.zero_le _)))
  have hQ : Row s h Q := ⟨g.first.small, fun i hi => g.first.fix i (Nat.lt_of_lt_of_le hi hbase)⟩
  have hOF := Nat.le_trans hot htf
  have hl : Row s h l := ⟨g.second.small, fun i hi =>
    g.second.fix i (Nat.lt_of_lt_of_le hi (Nat.le_trans hbase hOF))⟩
  have hJ := hQ.lift hP hh
  have hf : Front s h r (T 0) := ⟨step.dst.cut hr, Nat.le_trans hbase hot⟩
  have hqs : act s Q (T 0 r) < s := g.firstNew.dst.lt hr
  have hqt : act s Q (T 0 0) < s := g.firstNew.dst.lt (Nat.zero_le _)
  have hls : act s l (act s Q (T 0 r)) < s := by
    rw [← act_comp]
    exact g.skip.dst.lt hr
  have hlt : act s l (act s Q (T 0 0)) < s := by
    rw [← act_comp]
    exact g.skip.dst.lt (Nat.zero_le _)
  have hjf : act s (table s Q P) (F 0) ≤ act s Q (T 0 0) := by
    rw [g.start]
    exact act_mono (Nat.le_of_lt ((gap.trans step).before (Nat.zero_le _) (Nat.zero_le _)))
  have hxy := L.valid hx hP (Nat.le_of_eq hnow) hts
  have hq := test.move hf ⟨M.extOk hp hh hot hts, hxy, L.extOk hy hh hut hts⟩ hQ hqs hB
  change B (M.push Q (act s Q (T 0 0)) (M.push 0 (T 0 0) p),
    L.push Q (act s Q (T 0 0)) (L.push P (T 0 0) x),
    L.push Q (act s Q (T 0 0)) (L.push 0 (T 0 0) y)) (image s Q (T 0)) at hq
  rw [M.afterExt hp hh hot hts hQ (Nat.le_refl _) hqt,
    L.afterExt hy hh hut hts hQ (Nat.le_refl _) hqt] at hq
  have hfx : Fix s Q (cut x + 1) := fun i hi => g.first.fix i (Nat.lt_of_lt_of_le hi hcx)
  have hfy : Fix s Q (cut y + 1) := fun i hi => g.first.fix i (Nat.lt_of_lt_of_le hi hcy)
  have h₁ := o.liftInput hx hh hP hQ hfx (Nat.le_of_lt hus) hts hnow rfl hqt
  have h₂ := o.back hy hQ hfy (act_mono hut) hqt
  have hpp := M.valid hp hQ (act_mono hot) hqt
  have hxx := L.valid hx hJ (Nat.le_trans (act_mono huf) hjf) hqt
  have hyy := L.extOk hy hh (Nat.le_trans hut (act_ge (Nat.le_of_lt hts) Q)) hqt
  have hqm := mono (hf.map hqs) hpp (L.valid hxy hQ (Nat.le_refl _) hqt)
    (L.valid hy hQ (act_mono hut) hqt) hxx hyy h₁ h₂ hq
  have hll := test.move (x := (M.push Q (act s Q (T 0 0)) p,
    L.push (table s Q P) (act s Q (T 0 0)) x, L.push 0 (act s Q (T 0 0)) y))
    (hf.map hqs) ⟨hpp,hxx,hyy⟩ hl hls hqm
  change B (M.push l (act s l (act s Q (T 0 0))) (M.push Q (act s Q (T 0 0)) p),
    L.push l (act s l (act s Q (T 0 0))) (L.push (table s Q P) (act s Q (T 0 0)) x),
    L.push l (act s l (act s Q (T 0 0))) (L.push 0 (act s Q (T 0 0)) y))
    (image s l (image s Q (T 0))) at hll
  rw [M.mul hp hQ (act_mono hot) hqt hl (Nat.le_refl _) hlt,
    L.liftFixed hx hh hJ hl g.second.fix huf hfs hjf hqt
      (g.second.agree 0 (Nat.zero_le _)) hvs (Nat.le_refl _) hlt,
    g.row, L.afterExt hy hh (Nat.le_trans hut (act_ge (Nat.le_of_lt hts) Q))
      hqt hl (Nat.le_refl _) hlt,
    L.fixed hy hl (fun i hi => g.second.fix i (Nat.lt_of_lt_of_le hi huf))
      (act_mono (Nat.le_trans hut (act_ge (Nat.le_of_lt hts) Q))) hlt] at hll
  dsimp only
  rw [act_comp, image_comp]
  exact hll

end LTF.E
