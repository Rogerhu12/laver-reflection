import LTF.E.Reading
import LTF.E.Walk
import LTF.E.Rows
import LTF.E.Tests
import LTF.E.Geometry

/-! Return transport for a binary record. -/

namespace LTF.E
open Laver Laver.Columns

variable {s h H b N r : Nat} {X D : Type} {L : Slots s h X} {M : Slots s h D}
    {O PO U T A C : Col} {S : Nat → Col} {P W c Q : Nat} {x y : X} {p : D}

/-- Pull a test through the returning row on its own prefix, then follow
the two available edges. Applies both to the old eligibility test and
to the rejection on the opposite end of the comparison. -/
theorem Reverse.returnTest {K : D → Col → Prop}
    (g : Reverse s H b N O PO U T A C S P W c Q)
    (hb : b ≤ H) (hr : r ≤ b) (ht : Front s h r T)
    (ho : h ≤ O 0) (hw : Row s h W) (test : Test M r K)
    (hp : M.ok (T 0) p) (hK : K p T) :
    K (M.push (table s Q W) (image s Q (S 0) 0) p) (image s Q (S 0)) := by
  let I := table s Q W
  have hh := ht.base
  have hq : Row s h Q := ⟨g.first.small, fun i hi => g.first.fix i (Nat.lt_of_lt_of_le hi ho)⟩
  have hi : Row s h I := hq.lift hw hh
  have hrH := Nat.le_trans hr hb
  have hm : act s I (T r) < s :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (g.iHead r hr)) (g.old.src.lt hrH)
  have hi₀ : act s I (T 0) = image s Q A 0 := g.iHead 0 (Nat.zero_le _)
  have ea := g.old.trans g.skip
  have ha : Front s h r (image s Q A) := ⟨g.old.src.cut hrH,
    Nat.le_trans ht.start (Nat.le_trans (act_ge (Nat.le_of_lt (ht.lt (Nat.zero_le _))) I)
      (Nat.le_of_eq hi₀))⟩
  have ha₀ := ha.lt (Nat.zero_le _)
  have hpa := M.valid hp hi (Nat.le_of_eq hi₀) ha₀
  have hmK := test.move ht hp hi hm hK
  rw [hi₀] at hmK
  have haK := test.congr (ht.map hm) ha
    (by rw [show image s I T 0 = image s Q A 0 from hi₀]; exact hpa)
    (fun i h => g.iHead i (Nat.le_trans h hr)) hmK
  have hzK := test.edge hrH ea ha.start hpa haK
  have haz := Nat.le_of_lt (ea.before (Nat.zero_le _) (Nat.zero_le _))
  rwa [M.extend hp hh hi (Nat.le_of_eq hi₀) ha₀ haz (ea.dst.lt (Nat.zero_le _))] at hzK


/-- Specialization to a rejection with both inputs already at T. -/
theorem Reverse.reject {K : D × X × X → Col → Prop}
    (g : Reverse s H b N O PO U T A C S P W c Q)
    (hb : b ≤ H) (hr : r ≤ b) (ht : Front s h r T)
    (ho : h ≤ O 0) (hw : Row s h W) (test : Test (M.prod (L.prod L)) r K)
    (hp : M.ok (T 0) p) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (hK : K (p,x,y) T) :
    let z := image s Q (S 0) 0
    K (M.push (table s Q W) z p,L.push (table s Q W) z x,
      L.push (table s Q W) z y) (image s Q (S 0)) :=
  g.returnTest (p := (p,x,y)) hb hr ht ho hw test ⟨hp,hx,hy⟩ hK

section Query

variable {B : Col} {d : Source D} {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {G KG : D × X × X → Col → Prop} {low : X → Col → Prop}
    {pre : Nat → X → X → Prop} {cut : X → Nat} {elig : D → Col → Prop}
    {k e : Nat}

/-- The guard observed on the reader's chain can be moved to its Q-image.
The old parameters there are *the same* as on the rejection side. -/
theorem Reverse.guard
    (g : Reverse s H b N d.O d.PO U T A C S d.P W d.c Q)
    (a : Visit s H b N B d T W A C S) (v : Source.Valid M b d)
    (hr : r ≤ H) (test : Test (M.prod (L.prod L)) r G)
    (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (hG : G (M.push W (S 0 0) d.p,L.push (table s W d.P) (S 0 0) x,
      L.push 0 (S 0 0) y) (S 0)) :
    let z := image s Q (S 0) 0
    G (M.push (table s Q W) z (M.push 0 (T 0) d.p),
      L.push (comp s Q (table s W d.P)) z x, L.push Q z y) (image s Q (S 0)) := by
  have hh := v.left.base
  have hq : Row s (B H+1) Q := ⟨g.first.small, fun i hi =>
    g.first.fix i (Nat.lt_of_lt_of_le hi v.left.start)⟩
  have htp := Nat.le_of_lt a.gap
  have hS := a.skip.dst.lt (Nat.zero_le _)
  have ht := Nat.lt_trans a.gap hS
  have hwo := Nat.le_trans (Nat.le_of_eq a.start) htp
  have hwp := Nat.le_of_lt (a.input v)
  have hwP := a.row.lift v.row hh
  have hz : act s Q (S 0 0) < s := g.skip.dst.lt (Nat.zero_le _)
  have h := test.move (x := (M.push W (S 0 0) d.p,
    L.push (table s W d.P) (S 0 0) x,L.push 0 (S 0 0) y))
    ((frontOf a.run.first).cut hr)
    ⟨M.valid v.param a.row hwo hS,L.valid hx hwP hwp hS,L.extOk hy hh htp hS⟩
    hq (g.skip.dst.lt hr) hG
  have hqo := g.first.agree 0 (Nat.zero_le _)
  have hqt : act s (table s Q W) (T 0) ≤ act s Q (S 0 0) := by
    rw [← hqo,act_intertwine]
    exact act_mono hwo
  have he := M.intertwine v.param hh hq a.row (Nat.le_of_eq hqo) ht hwo hS
    hqt (Nat.le_refl _) hz
  rw [M.fixed v.param hq g.first.fix (Nat.le_of_eq hqo) ht] at he
  simp only [Slots.prod, ← he, L.mul hx hwP hwp hS hq (Nat.le_refl _) hz,
    L.afterExt hy hh htp hS hq (Nat.le_refl _) hz] at h
  exact h

/-- An eight-step comparison on arbitrary usable chains. This is the only
conflict rule required below, and it is independent of the record reader. -/
def WalkCloses (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (N : Nat)
    (elig : D → Col → Prop) (low : X → Col → Prop) (pre : Nat → X → X → Prop)
    (G KG : D × X × X → Col → Prop) : Prop :=
  ∀ {Z : Nat → Col} {p a b}, Run s H B N Z → M.ok (Z 0 0) p → elig p (Z 0) →
    Walk L low pre (Z 0) 8 a b → G (p,a) (Z 0) → KG (p,b) (Z 0) → False

/-- An in-range read and the rejection of the true current guard cannot
coexist. The second label y is given at T. No image bound for Q at the
top of T is needed. -/
theorem read_conflict (v : Source.Valid M b d) (hb : 2 ≤ b) (hH : b < H)
    (old : Edge s H d.O d.PO) (gap : Edge s H d.PO U) (step : Edge s H U T)
    (sync : act s d.P (U 0) = T 0)
    (ord : SlotOrder L cut pre) (refl : ∀ {t a}, L.ok t a → pre t a a)
    (ltst : Test L 1 low) (etst : Test M e elig) (he : e ≤ b)
    (gtst : Test (M.prod (L.prod L)) r G) (hr : r ≤ H)
    (ktst : Test (M.prod (L.prod L)) k KG) (hk : k ≤ b)
    (close : WalkCloses M L N elig low pre G KG)
    (hx : L.ok (U 0) x) (hy : L.ok (T 0) y)
    (cx : cut x < d.c) (cy : cut y < d.c) (cx' : cut (L.push d.P (T 0) x) < d.c)
    (lx : low (L.push 0 (T 0) x) T) (ly : low y T) (lx' : low (L.push d.P (T 0) x) T)
    (ep : elig (M.push 0 (T 0) d.p) T)
    (read : Read M L b N G d (L.push 0 (T 0) x) y T)
    (rej : KG (M.push 0 (T 0) d.p,L.push d.P (T 0) x,y) T) : False := by
  obtain ⟨w,A,C,S,a,g⟩ := read
  obtain ⟨q,f⟩ := bridgeReverse hb hH old gap step v.sync sync a.fix v.cut
    a.old a.skip a.edges a.last a.left a.right a.head
  have ho := v.left.start
  have hh := v.left.base
  have hot := Nat.le_of_lt (((old.trans gap).trans step).before (Nat.zero_le _) (Nat.zero_le _))
  have hut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have ft : Front s (B H+1) H T := ⟨step.dst, Nat.le_trans ho hot⟩
  have ht := ft.lt (Nat.zero_le _)
  have hq : Row s (B H+1) q := ⟨f.first.small, fun i hi =>
    f.first.fix i (Nat.lt_of_lt_of_le hi ho)⟩
  have hqn := Nat.lt_trans f.bound (step.dst.lt hH)
  have u := a.run.map hq hqn
  have hzt := Nat.le_trans (Nat.le_of_eq (f.iHead 0 (Nat.zero_le _)))
    (Nat.le_of_lt ((f.old.trans f.skip).before (Nat.zero_le _) (Nat.zero_le _)))
  have hp := M.extOk v.param hh hot ht
  have pz := M.valid hp (hq.lift a.row hh) hzt (f.skip.dst.lt (Nat.zero_le _))
  have hb' := Nat.le_of_lt hH
  have eg := f.returnTest hb' he (ft.cut (Nat.le_trans he hb')) ho a.row etst hp ep
  have walk := f.walk (by omega) hH (v.left.cut (by omega)) v.cut step v.row a.row
    sync ord refl ltst hx hy cx cy cx' lx ly lx'
  have guard := f.guard a v hr gtst (L.extOk hx hh hut ht) hy g
  have reject := f.reject hb' hk (ft.cut (Nat.le_trans hk hb')) ho a.row ktst hp
    (L.valid hx v.row (Nat.le_of_eq sync) ht) hy rej
  exact close u pz eg walk guard reject

/-- Supply the qualifications from the old source and arbitrary new inputs.
Only two synchronized coordinates are needed for the low input tests. -/
theorem read_conflict_at (v : Source.Valid M b d) (hb : 2 ≤ b) (hH : b < H)
    (old : Edge s H d.O d.PO) (gap : Edge s H d.PO U) (step : Edge s H U T)
    (sync : ∀ i, i ≤ 1 → act s d.P (U i) = T i)
    (ord : SlotOrder L cut pre) (refl : ∀ {t a}, L.ok t a → pre t a a)
    (ltst : Test L 1 low) (etst : Test M e elig) (he : e ≤ b)
    (gtst : Test (M.prod (L.prod L)) r G) (hr : r ≤ H)
    (ktst : Test (M.prod (L.prod L)) k KG) (hk : k ≤ b)
    (close : WalkCloses M L N elig low pre G KG)
    (hx : L.ok (U 0) x) (hy : L.ok (U 0) y)
    (cx : cut x < d.c) (cy : cut y < d.c) (cx' : act s d.P (cut x) < d.c)
    (lx : low x U) (ly : low y U) (ep : elig d.p d.O)
    (read : Read M L b N G d (L.push 0 (T 0) x) (L.push 0 (T 0) y) T)
    (rej : KG (M.push 0 (T 0) d.p,L.push d.P (T 0) x,L.push 0 (T 0) y) T) : False := by
  have u := Nat.le_trans v.left.start
    (Nat.le_of_lt ((old.trans gap).before (Nat.zero_le _) (Nat.zero_le _)))
  have hu := step.src.lt (Nat.zero_le _)
  have ht := step.dst.lt (Nat.zero_le _)
  have hut := Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))
  have ht' : Front s (B H+1) 1 T := ⟨step.dst.cut (by omega), Nat.le_trans u hut⟩
  have hu' : Front s (B H+1) 1 U := ⟨step.src.cut (by omega), u⟩
  have hs := sync 0 (Nat.zero_le _)
  have hp : act s d.P (U 1) < s :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (sync 1 (Nat.le_refl _))) ht'.top
  have lx' := ltst.move hu' hx v.row hp lx
  rw [hs] at lx'
  have hv := L.valid hx v.row (Nat.le_of_eq hs) ht
  have hv' : L.ok (image s d.P U 0) (L.push d.P (T 0) x) := by
    change L.ok (act s d.P (U 0)) _
    rwa [hs]
  have hxy := ltst.congr (hu'.map hp) ht' hv' sync lx'
  have hh := v.left.base
  have hcy : cut (L.push 0 (T 0) y) < d.c := by
    have hcs := Nat.le_of_lt (Nat.lt_trans v.cut (v.left.lt (Nat.zero_le _)))
    rw [ord.cutMove hy (Row.id hh)
      (by rw [act_zero (Nat.le_of_lt hu)]; exact hut) ht, act_zero (Nat.le_trans (Nat.le_of_lt cy) hcs)]
    exact cy
  have hcx : cut (L.push d.P (T 0) x) < d.c := by
    rw [ord.cutMove hx v.row (Nat.le_of_eq hs) ht]
    exact cx'
  exact read_conflict v hb hH old gap step hs ord refl ltst etst he gtst hr ktst hk close
    hx (L.extOk hy hh hut ht) cx hcy hcx
    (ltst.edge (by omega) step u hx lx) (ltst.edge (by omega) step u hy ly) hxy
    (etst.edge (Nat.le_trans he (Nat.le_of_lt hH)) ((old.trans gap).trans step)
      v.left.start v.param ep) read rej

end Query
end LTF.E
