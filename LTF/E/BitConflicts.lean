import LTF.E.BitLaws
import LTF.E.StorageCommands

/-! The conflict tests for a qualified record. The first needs just one
more edge; the second is local. No exclusion is built into either read. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b N r t : Nat} {B A T U : Col} {D X : Type}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G J : D × X × X → Col → Prop} {low : X → Col → Prop}
  {range : Source D → X → X → Prop} {d : Source D} {x y : X}
  {R S : Source D → X → X → Col → Prop}

/-- Preservation of the input-cell bounds when both inputs are moved. -/
def RangeMove (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b : Nat)
    (range : Source D → X → X → Prop) : Prop :=
  ∀ {d j t x y}, Source.Valid M b d → Row s (B H+1) j → d.PO b < t → t < s →
    act s j t < s → L.ok t x → L.ok t y → range d x y →
      range (d.shift M j) (L.push j (act s j t) x) (L.push j (act s j t) y)

private def Moves (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b r : Nat)
    (R : Source D → X → X → Col → Prop) : Prop :=
  ∀ {d T x y j}, Source.Valid M b d → Front s (B H+1) r T →
    d.PO b < T 0 → L.ok (T 0) x → L.ok (T 0) y → Row s (B H+1) j →
    act s j (T r) < s → R d x y T →
    R (d.shift M j) (L.push j (act s j (T 0)) x) (L.push j (act s j (T 0)) y)
      (image s j T)

private theorem movesRead (a : Test (M.prod (L.prod L)) t G) (ht : t ≤ H) :
    Moves M L b 3 (Read M L b N G) :=
  fun src ft _ hx hy hj hjt p => read_move a ht src (ft.cut (by decide)) hx hy hj
    ((ft.map hjt).lt (by decide : 2 ≤ 3)) p

private theorem movesRefuse : Moves M L b 4 (Refuse M L b N G) :=
  fun src ft hs hx hy hj hjt p => refuse_move src (ft.cut (by decide)) hs hx hy hj
    ((ft.map hjt).lt (by decide : 3 ≤ 4)) p

private theorem denyTwoSigns (a : Moves M L b r R) (c : Moves M L b r S)
    (lo : Test L 1 low) (rm : RangeMove M L b range) (hr : 1 ≤ r)
    (src : Source.Valid M b d) (ft : Front s (B H+1) (r+1) T)
    (hs : d.PO b < T 0) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (lx : low x T) (ly : low y T) (ran : range d x y) (m : R d x y T) (n : S d x y T) :
    Denies M r (DenyTwo M L r low range R S) d T := by
  intro j hj ht no
  have f := ft.cut (Nat.le_succ _)
  have jr := (ft.map ht).lt (Nat.le_succ _)
  have fj := f.map jr
  have t₀ := f.lt (Nat.zero_le _)
  have j₀ : act s j (T 0) < s := fj.lt (Nat.zero_le _)
  have bound := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) j₀
  have src' := src.map hj bound
  have hs' := act_strict bound hs
  have hx' := L.valid hx hj (Nat.le_refl _) j₀
  have hy' := L.valid hy hj (Nat.le_refl _) j₀
  have lx' := lo.move (f.cut hr) hx hj (fj.lt hr) lx
  have ly' := lo.move (f.cut hr) hy hj (fj.lt hr) ly
  have ran' := rm src hj hs t₀ j₀ hx hy ran
  have m' := a src f hs hx hy hj jr m
  have n' := c src f hs hx hy hj jr n
  have id := Row.id f.base
  have zero (i : Nat) (hi : i ≤ r) : act s 0 (image s j T i) < s := by
    rw [act_zero (Nat.le_of_lt (fj.lt hi))]; exact fj.lt hi
  have z₀ := zero 0 (Nat.zero_le _)
  have zr := zero _ (Nat.le_refl _)
  exact no 0 id zr _ _ (L.valid hx' id (Nat.le_refl _) z₀)
    (L.valid hy' id (Nat.le_refl _) z₀)
    (lo.move (fj.cut hr) hx' id (zero 1 hr) lx')
    (lo.move (fj.cut hr) hy' id (zero 1 hr) ly')
    (rm src' id hs' j₀ z₀ hx' hy' ran')
    (a src' fj hs' hx' hy' id zr m') (c src' fj hs' hx' hy' id zr n')

theorem reads_force_bit_test {t' : Nat}
    (a : Test (M.prod (L.prod L)) t G) (ht : t ≤ H)
    (c : Test (M.prod (L.prod L)) t' J) (ht' : t' ≤ H)
    (lo : Test L 1 low) (rm : RangeMove M L b range)
    (src : Source.Valid M b d) (ft : Front s (B H+1) 4 T)
    (hs : d.PO b < T 0) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (lx : low x T) (ly : low y T) (ran : range d x y)
    (m : Read M L b N G d x y T) (n : Read M L b N J d x y T) :
    D1 M L b N low range G J d T :=
  denyTwoSigns (movesRead a ht) (movesRead c ht') lo rm (by decide)
    src ft hs hx hy lx ly ran m n

theorem refusals_force_denial (lo : Test L 1 low) (rm : RangeMove M L b range)
    (src : Source.Valid M b d) (ft : Front s (B H+1) 5 T)
    (hs : d.PO b < T 0) (hx : L.ok (T 0) x) (hy : L.ok (T 0) y)
    (lx : low x T) (ly : low y T) (ran : range d x y)
    (m : Refuse M L b N G d x y T) (n : Refuse M L b N J d x y T) :
    Denies M 4 (D2 M L b N low range G J) d T :=
  denyTwoSigns movesRefuse movesRefuse lo rm (by decide)
    src ft hs hx hy lx ly ran m n

/-- Opposite in-range reads conflict as soon as a successor is available.
The untouched second bit is irrelevant to this direction. -/
theorem Qualified.direct {t' : Nat} {Y : Source D → Col → Prop}
    (q : Qualified M b (D1 M L b N low range G J) Y d A T)
    (a : Test (M.prod (L.prod L)) t G) (ht : t ≤ H)
    (c : Test (M.prod (L.prod L)) t' J) (ht' : t' ≤ H)
    (lo : Test L 1 low) (rm : RangeMove M L b range) (rb : RangeBack M L b range)
    (src : Source.Valid M b d) (fa : Front s (B H+1) 5 A) (hc : A 0 = d.c)
    (ha : A 5 < T 0) (ft : Front s (B H+1) H T) (hH : 6 ≤ H)
    (hs : d.PO b < T 0) (step : Edge s H T U)
    (hx : L.ok (T 0) x) (hy : L.ok (T 0) y) (lx : low x T) (ly : low y T)
    (ran : range d x y) (m : Read M L b N G d x y T) (n : Read M L b N J d x y T) :
    False := by
  have test := D1_test (N := N) (G := G) (J := J) lo rb
  have d₁ := reads_force_bit_test a ht c ht' lo rm src (ft.cut (by omega))
    hs hx hy lx ly ran m n
  have later := q.1.edge test src fa ha ft (by omega) hs step
  obtain ⟨_,w⟩ := q.2.2
  have stored := test.store src fa hc (ft.cut hH) w hs
    (step.before (by omega) (Nat.zero_le _)) d₁
  have tu := step.before (Nat.zero_le _) (Nat.zero_le _)
  have fu : Front s (B H+1) 1 U := ⟨step.dst.cut (by omega),
    Nat.le_trans ft.start (Nat.le_of_lt tu)⟩
  exact later.clash test src fa fu (Nat.lt_trans ha tu) (Nat.lt_trans hs tu) stored

/-- Opposite in-range refusals conflict already at the current column by
extracting a row from the second bit. -/
theorem Qualified.inverse {Y : Source D → Col → Prop}
    (q : Qualified M b Y (D2 M L b N low range G J) d A T)
    (lo : Test L 1 low) (rm : RangeMove M L b range) (rb : RangeBack M L b range)
    (src : Source.Valid M b d) (fa : Front s (B H+1) 5 A) (hc : A 0 = d.c)
    (ft : Front s (B H+1) 6 T) (hs : d.PO b < T 0)
    (hx : L.ok (T 0) x) (hy : L.ok (T 0) y) (lx : low x T) (ly : low y T)
    (ran : range d x y) (m : Refuse M L b N G d x y T) (n : Refuse M L b N J d x y T) :
    False := by
  obtain ⟨_,w⟩ := q.2.2
  exact (D2_test lo rb).extract src fa hc ft w hs q.2.1
    (refusals_force_denial lo rm src (ft.cut (by decide)) hs hx hy lx ly ran m n)

end LTF.E
