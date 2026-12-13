import LTF.E.Storage

/-! Stability of the bit rejection test and of the three qualifications
taken together. -/
namespace LTF.E
open Laver Laver.Columns

variable {s h H b j : Nat} {D : Type} {M : Slots s h D}
  {d : Source D} {A T U : Col} {Y₁ Y₂ Y : Source D → Col → Prop}

theorem DenyBit.move (a : DenyBit M b Y d A T)
    (src : Source.Valid M b d) (ft : Front s h 1 T) (hs : d.PO b < T 0)
    (hj : Row s h j) :
    DenyBit M b Y (d.shift M j) (image s j A) (image s j T) := by
  intro k hk ht
  have hkj := Nat.lt_of_le_of_lt (act_mono (act_mono (Nat.le_of_lt hs)))
    ((((ft.map (show act s j (T 1) < s from
      Nat.lt_of_le_of_lt (act_ge (act_le _ _ _) k) ht)).map ht)).lt (Nat.zero_le _))
  rw [src.compose hj hk hkj,← image_comp]
  have f := a _ (hk.comp hj) (by rw [act_comp]; exact ht)
  rw [act_comp] at f; exact f

theorem DenyBit.clash (a : DenyBit M b Y d A T) (test : StorageTest M b Y)
    (src : Source.Valid M b d) (fa : Front s h 5 A)
    (ft : Front s h 1 T) (ha : A 5 < T 0) (hs : d.PO b < T 0)
    (stored : Stored M b Y d A (T 0)) : False := by
  have ht := Nat.le_of_lt (ft.lt (Nat.zero_le _))
  have id := Row.id ft.base
  have no := a 0 id (show act s 0 (T 1) < s by rw [act_zero (Nat.le_of_lt ft.top)]; exact ft.top)
  rw [act_zero ht] at no
  exact no ((Stored.invisible test src fa ht ha hs ht id
    (fun _ hi => act_zero (by omega))).mp stored)

theorem DenyBit.edge (a : DenyBit M b Y d A T) (test : StorageTest M b Y)
    (src : Source.Valid M b d) (fa : Front s h 5 A) (ha : A 5 < T 0)
    (ft : Front s h H T) (hH : 1 ≤ H) (hs : d.PO b < T 0)
    (step : Edge s H T U) : DenyBit M b Y d A U := by
  obtain ⟨q,w⟩ := step.atPos 0 hH
  have hq : Row s h q := ⟨w.small,fun i hi => w.fix i (Nat.lt_of_lt_of_le hi ft.start)⟩
  intro j hj j₁ bit
  have t₀ := ft.lt (Nat.zero_le _)
  have j₀ := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (step.before (Nat.zero_le _) hH))) j₁
  have jr := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) j₀
  have ja := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt ha)) j₀
  have lfix := fix_lift (Nat.le_of_lt t₀) w.fix j
  have hl := hj.lift hq ft.base
  have end' := Nat.lt_of_le_of_lt (act_mono (step.dst.mono (Nat.zero_le _) hH)) j₁
  have kbit := (Stored.invisible test (src.map hj jr) (fa.map ja)
    (Nat.le_of_lt end') (act_strict ja ha) (act_strict jr hs)
    (Nat.le_of_lt j₀) hl lfix).mp bit
  have ld' : act s (table s j q) (act s j (d.PO b)) < s := by
    rw [act_intertwine,w.fix _ hs]; exact jr
  rw [src.compose hj hl ld',comp_intertwine,image_intertwine,← image_comp] at kbit
  have top := compression w step.dst hH (step.before hH (Nat.zero_le _)) j₁
  have no := a _ (hj.comp hq) top
  rw [act_comp,w.agree 0 (Nat.zero_le _)] at no
  exact no kbit

/-- Qualification consists only of the two bit tests and the cell witness. -/
def Qualified (M : Slots s h D) (b : Nat) (Y₁ Y₂ : Source D → Col → Prop)
    (d : Source D) (A T : Col) : Prop :=
  DenyBit M b Y₁ d A T ∧ Stored M b Y₂ d A (T 0) ∧ Eligible s A T

theorem Qualified.move (a : Qualified M b Y₁ Y₂ d A T) (test : StorageTest M b Y₂)
    (src : Source.Valid M b d) (fa : Front s h 5 A) (ft : Front s h 6 T)
    (hs : d.PO b < T 0) (hj : Row s h j) (ht : act s j (T 6) < s) :
    Qualified M b Y₁ Y₂ (d.shift M j) (image s j A) (image s j T) :=
  ⟨a.1.move src (ft.cut (by decide)) hs hj, a.2.1.move test src fa
    (Nat.le_of_lt (ft.lt (Nat.zero_le _))) hj ((ft.map ht).lt (Nat.zero_le _)),
    a.2.2.move (Nat.le_of_lt (fa.lt (Nat.zero_le _))) j⟩

theorem Qualified.edge (a : Qualified M b Y₁ Y₂ d A T) (test : StorageTest M b Y₁)
    (src : Source.Valid M b d) (fa : Front s h 5 A) (ha : A 5 < T 0)
    (ft : Front s h H T) (hH : 6 ≤ H) (hs : d.PO b < T 0)
    (step : Edge s H T U) : Qualified M b Y₁ Y₂ d A U :=
  ⟨a.1.edge test src fa ha ft (by omega) hs step,
   a.2.1.extend (Nat.le_of_lt (step.before (Nat.zero_le _) (Nat.zero_le _))),
   a.2.2.edge fa.toGood ha hH step⟩

end LTF.E
