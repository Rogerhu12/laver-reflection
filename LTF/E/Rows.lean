import LTF.E.Slots

/-! Exact identities of finite row names for transport of record data. -/

namespace LTF.E
open Laver

variable {s j k a b u t : Nat}

theorem fix_full (hj : j < 2^s) (hf : Fix s j s) : j = 0 := by
  have hv := (fix_iff (Nat.le_refl s) j).mp hf
  have he := (v_top s j).mp (Nat.le_antisymm (v_le s j) hv)
  rwa [Nat.mod_eq_of_lt hj] at he

theorem row_unit_right (hj : j < 2^s) : comp s j 0 = j :=
  (comp_zero s j).1.trans (Nat.mod_eq_of_lt hj)

theorem row_unit_left (hj : j < 2^s) : comp s 0 j = j :=
  (comp_zero s j).2.trans (Nat.mod_eq_of_lt hj)

/-- Covariance of the row sending an input to the second prefix. -/
theorem lifted_input (s j w p : Nat) :
    comp s (table s (table s j w) (table s j p)) j =
      comp s j (table s w p) := by
  rw [← ld, comp_intertwine]

/-- Acting on the origin after an action invisible at a later slot
can be realized by a new invisible action on the transformed origin. -/
theorem invisible_lift (hu : u ≤ s) (hk : Fix s k u) (j p : Nat) :
    Fix s (table s j k) (act s j u) ∧
    table s j (table s k p) = table s (table s j k) (table s j p) :=
  ⟨fix_lift hu hk j, ld s j k p⟩

/-- The row inserted on the left fixes both endpoints. The upper bound
in the source may be sent to the absorbing value s. -/
theorem replacement_square {w l p : Nat} (hu : u ≤ s) (hl : Fix s l u)
    (ha : a < u) (hb : b < u) (hwa : act s w a < s) (hwb : act s w b < s) :
    Fix s (table s w l) (act s w a + 1) ∧
    Fix s (table s w l) (act s w b + 1) ∧
    comp s (table s w (table s l p)) (table s w l) =
      comp s (table s w l) (table s w p) := by
  have h := fix_lift hu hl w
  refine ⟨fun i hi => h i (Nat.lt_of_lt_of_le hi (act_strict hwa ha)),
          fun i hi => h i (Nat.lt_of_lt_of_le hi (act_strict hwb hb)), ?_⟩
  rw [ld, comp_intertwine]

namespace Slots

variable {X : Type} {h l p v w z : Nat} (P : Slots s h X) {x y : X}

theorem intertwine (hx : P.ok t x) (hh : h ≤ s) (hj : Row s h j) (hk : Row s h k)
    (hvj : act s j t ≤ v) (hv : v < s) (huk : act s k t ≤ u) (hu : u < s)
    (hwv : act s (table s j k) v ≤ w) (hwu : act s j u ≤ w) (hw : w < s) :
    P.push (table s j k) w (P.push j v x) = P.push j w (P.push k u x) := by
  rw [P.mul hx hj hvj hv (hj.lift hk hh) hwv hw, comp_intertwine,
    P.mul hx hk huk hu hj hwu hw]

/-- Replacing the origin row by its lift through a row fixing an initial
interval does not change the image of a newly chosen input. This does not
require a preimage for the input, or a strict bound on the lifted cut. -/
theorem replaceRow (hx : P.ok t x) (hh : h ≤ s) (hl : Row s h l)
    (hp : Row s h p) (hw : Row s h w) (hu : u ≤ s) (hf : Fix s l u)
    (ha : a < u) (hb : b < u) (hab : act s p a = b)
    (ht : t ≤ act s w a) (hz : act s w b ≤ z) (hs : z < s) :
    P.push (table s w (table s l p)) z x = P.push (table s w p) z x := by
  have hab' := Nat.le_of_eq hab
  have ha' := Nat.le_trans (act_ge (by omega : a ≤ s) p) hab'
  have hwa := Nat.lt_of_le_of_lt (Nat.le_trans (act_mono ha') hz) hs
  have hwb := Nat.lt_of_le_of_lt hz hs
  obtain ⟨hfa, hfb, he⟩ := replacement_square (p := p) hu hf ha hb hwa hwb
  have hU := hw.lift hl hh
  have hV := hw.lift (hl.lift hp hh) hh
  have hB := hw.lift hp hh
  have hut := Nat.le_trans (act_mono (a := table s w l) ht)
    (Nat.le_of_eq (hfa _ (Nat.lt_succ_self _)))
  have hvz : act s (table s w (table s l p)) (act s w a) ≤ z := by
    rw [act_intertwine, ← hf a ha, act_intertwine, hab, hf b hb]
    exact hz
  have hbt : act s (table s w p) t ≤ act s w b := by
    apply Nat.le_trans (act_mono ht)
    rw [act_intertwine, hab]
    exact Nat.le_refl _
  have hub : act s (table s w l) (act s w b) ≤ z := by
    rw [hfb _ (Nat.lt_succ_self _)]
    exact hz
  calc
    _ = P.push (table s w (table s l p)) z (P.push 0 (act s w a) x) :=
      (P.afterExt hx hh ht hwa hV hvz hs).symm
    _ = P.push (table s w (table s l p)) z (P.push (table s w l) (act s w a) x) := by
      rw [P.fixed hx hU (fun i hi => hfa i (by omega)) hut hwa]
    _ = P.push (table s w l) z (P.push (table s w p) (act s w b) x) := by
      rw [P.mul hx hU hut hwa hV hvz hs, he, P.mul hx hB hbt hwb hU hub hs]
    _ = P.push 0 z (P.push (table s w p) (act s w b) x) :=
      P.fixed (P.valid hx hB hbt hwb) hU (fun i hi => hfb i (by omega)) hub hs
    _ = _ := P.extend hx hh hB hbt hwb hz hs

/-- Equality still holds in every later slot, even when the later row
sends the cut to s. -/
theorem replaceRowAfter (hx : P.ok t x) (hh : h ≤ s) (hl : Row s h l)
    (hp : Row s h p) (hj : Row s h j) (hw : Row s h w) (hu : u ≤ s) (hf : Fix s l u)
    (ha : a < u) (hb : b < u) (hab : act s p a = b)
    (ht : t ≤ act s w (act s j a)) (hz : act s w (act s j b) ≤ z) (hs : z < s) :
    P.push (table s w (table s j (table s l p))) z x =
      P.push (table s w (table s j p)) z x := by
  rw [← comp_table s w j, ← comp_table s w j]
  rw [← act_comp] at ht hz
  exact P.replaceRow hx hh hl hp (hw.comp hj) hu hf ha hb hab ht hz hs

/-- Compare the outputs in all common slots. For a label, r compares
the current tables at every input. For a number it can be equality. -/
def Futures (r : X → X → Prop) (t : Nat) (x y : X) : Prop :=
  ∀ {j v}, Row s h j → act s j t ≤ v → v < s → r (P.push j v x) (P.push j v y)

/-- One local implication, without quantification over any further slot. -/
def Back (cut : X → Nat) (r : X → X → Prop) : Prop :=
  ∀ {t x l v}, P.ok t x → Row s h l → Fix s l (cut x) →
    act s l t ≤ v → v < s → r (P.push l v x) (P.push 0 v x)

variable {r : X → X → Prop}

theorem futures_now (hx : P.ok t x) (hy : P.ok t y) (hh : h ≤ s) (ht : t < s)
    (hf : P.Futures r t x y) : r x y := by
  have hr := hf (Row.id hh) (Nat.le_of_eq (act_zero (Nat.le_of_lt ht))) ht
  rwa [P.unit hx, P.unit hy] at hr

theorem futures_map (hx : P.ok t x) (hy : P.ok t y) (hf : P.Futures r t x y)
    (hl : Row s h l) (htv : act s l t ≤ v) (hv : v < s) :
    P.Futures r v (P.push l v x) (P.push l v y) := by
  intro j w hj hjw hw
  rw [P.mul hx hl htv hv hj hjw hw, P.mul hy hl htv hv hj hjw hw]
  apply hf (hj.comp hl) _ hw
  rw [act_comp]
  exact Nat.le_trans (act_mono htv) hjw

/-- A local comparison with the extension suffices to compare *all*
future slots. The cut inequality allows a constant zero cut for numbers. -/
theorem backOrder {cut : X → Nat}
    (hc : ∀ {t x j v}, P.ok t x → Row s h j → act s j t ≤ v → v < s →
      cut (P.push j v x) ≤ act s j (cut x))
    (hback : P.Back cut r) (hh : h ≤ s) (hx : P.ok t x) (ht : t ≤ s)
    (hcut : cut x ≤ s) (hl : Row s h l) (hf : Fix s l (cut x))
    (htv : act s l t ≤ v) (hv : v < s) : P.Futures r v (P.push l v x) (P.push 0 v x) := by
  intro j w hj hjw hw
  have htv' := Nat.le_trans (act_ge ht l) htv
  have htw := Nat.le_trans (act_mono htv') hjw
  have hjs := Nat.lt_of_le_of_lt htw hw
  have hjx := P.valid hx hj (Nat.le_refl _) hjs
  have hk := hj.lift hl hh
  have hkf : Fix s (table s j l) (cut (P.push j (act s j t) x)) := by
    intro i hi
    exact fix_lift hcut hf j i (Nat.lt_of_lt_of_le hi (hc hx hj (Nat.le_refl _) hjs))
  have hkw : act s (table s j l) (act s j t) ≤ w := by
    rw [act_intertwine]
    exact Nat.le_trans (act_mono htv) hjw
  have hr := hback hjx hk hkf hkw hw
  rw [P.intertwine hx hh hj hl (Nat.le_refl _) hjs htv hv hkw hjw hw,
    P.extend hx hh hj (Nat.le_refl _) hjs htw hw] at hr
  rwa [P.afterExt hx hh htv' hv hj hjw hw]

end Slots

/-- Properties used when comparing two inputs along a finite path.
The construction below derives them for the order on all future slots. -/
structure SlotOrder {s h : Nat} {X : Type} (D : Slots s h X)
    (cut : X → Nat) (pre : Nat → X → X → Prop) : Prop where
  cutMove : ∀ {t x j v}, D.ok t x → Row s h j → act s j t ≤ v → v < s →
    cut (D.push j v x) = act s j (cut x)
  mono : ∀ {t x y j v}, D.ok t x → D.ok t y → pre t x y → Row s h j →
    act s j t ≤ v → v < s → pre v (D.push j v x) (D.push j v y)
  back : ∀ {t x j v}, D.ok t x → Row s h j → Fix s j (cut x + 1) →
    act s j t ≤ v → v < s → pre v (D.push j v x) (D.push 0 v x)

theorem Slots.futuresOrder {h : Nat} {X : Type} (D : Slots s h X)
    {cut : X → Nat} {r : X → X → Prop} (hh : h ≤ s)
    (hb : ∀ {t x}, D.ok t x → cut x < s)
    (hc : ∀ {t x j v}, D.ok t x → Row s h j → act s j t ≤ v → v < s →
      cut (D.push j v x) = act s j (cut x))
    (hr : D.Back (fun x => cut x + 1) r) : SlotOrder D cut (D.Futures r) where
  cutMove := hc
  mono hx hy hf hj hjv hv := D.futures_map hx hy hf hj hjv hv
  back := by
    intro t x j v hx hj hf hjv hv
    have ht : t ≤ s := by
      by_cases h : t ≤ s
      · exact h
      have : act s j s ≤ v := Nat.le_trans (act_mono (by omega)) hjv
      rw [act_top] at this
      omega
    intro a b ha hab hbs
    have move {t x j v} (a : D.ok t x) (b : Row s h j) (c : act s j t ≤ v) (d : v < s) :
        cut (D.push j v x) + 1 ≤ act s j (cut x + 1) := by
      rw [hc a b c d]
      have hs := hb (D.valid a b c d)
      rw [hc a b c d] at hs
      exact act_strict hs (Nat.lt_succ_self _)
    exact D.backOrder (cut := fun z => cut z + 1) move hr hh hx ht (hb hx) hj hf hjv hv ha hab hbs

end LTF.E
