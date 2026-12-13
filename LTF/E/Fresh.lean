import LTF.E.StorageCommands

/-! A compressed query binds both input values after the action. There
is no requirement of preimages in the original column or of an action
defined on the whole final column. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b N r : Nat} {B U V W : Col} {D X : Type}
  {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
  {G J : D × X × X → Col → Prop} {low : X → Col → Prop}
  {range : Source D → X → X → Prop} {d : Source D}
  {R S : Source D → X → X → Col → Prop}

private def Relocate (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b r : Nat)
    (R : Source D → X → X → Col → Prop) : Prop :=
  ∀ {d T U j t x y}, Source.Valid M b d → Front s (B H+1) r T →
    d.PO b < T 0 → d.PO b < t → t ≤ s → Row s (B H+1) j → Fix s j t →
    (∀ i, i ≤ r → T i = U i) → L.ok (T 0) x → R d x y T → R (d.shift M j) x y U

private theorem relocateRead : Relocate M L b 2 (Read M L b N G) := by
  intro d T U j t x y src _ _ g le hj hf e hx p
  exact read_raise (fun i hi => e i (by omega)) (Nat.le_of_eq (e 2 (by decide)))
    ((read_fixed src hj le hf g hx).mpr p)

private theorem relocateRefuse : Relocate M L b 3 (Refuse M L b N G) := by
  intro d T U j t x y src f gap g le hj hf e hx p
  exact refuse_raise (fun i hi => e i (by omega)) (Nat.le_of_eq (e 3 (by decide)))
    ((refuse_fixed src f gap hx hj le hf g).mpr p)

private theorem compressedPair (src : Source.Valid M b d) (rb : RangeBack M L b range)
    (lo : Test L 1 low) (gap : d.PO b < U 0)
    (uv : Edge s H U V) (vw : Edge s H V W) (hr : r+1 ≤ H) (hr₁ : 1 ≤ r)
    (a : Relocate M L b r R) (c : Relocate M L b r S)
    (cl : ∀ j, Row s (B H+1) j → act s j (V H) < s →
      ∀ x y, L.ok (act s j (U 0)) x → L.ok (act s j (U 0)) y →
      low x (image s j U) → low y (image s j U) → range (d.shift M j) x y →
      R (d.shift M j) x y (image s j U) → S (d.shift M j) x y (image s j U) → False) :
    DenyTwo M L (r+1) low range R S d W := by
  intro j hj hs x y hx hy lx ly ran p q
  have uw := uv.trans vw
  obtain ⟨z,w⟩ := uw.atPos r hr
  have h₀ := Nat.le_trans src.right.start
    (Nat.le_trans (src.right.mono (Nat.zero_le _) (Nat.le_refl _)) (Nat.le_of_lt gap))
  have hz : Row s (B H+1) z := ⟨w.small,fun i hi => w.fix _ (Nat.lt_of_lt_of_le hi h₀)⟩
  let k := comp s j z
  let l := table s j z
  have hk : Row s (B H+1) k := hj.comp hz
  have hl : Row s (B H+1) l := hj.lift hz src.left.base
  have kt : act s k (V H) < s := compression w vw.dst hr vw.sep hs
  have ku := (uv.map kt).src
  have f : Front s (B H+1) (r+1) W :=
    ⟨vw.dst.cut hr, Nat.le_trans h₀ (Nat.le_of_lt (uw.before (Nat.zero_le _) (Nat.zero_le _)))⟩
  have f' : Front s (B H+1) H (image s k U) :=
    ⟨ku, Nat.le_trans h₀ (act_ge (Nat.le_of_lt (uv.src.lt (Nat.zero_le _))) k)⟩
  have fj := f.map hs
  have fr := fj.cut (Nat.le_succ r)
  have j₀ : act s j (W 0) < s := fj.lt (Nat.zero_le _)
  have jr := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (Nat.lt_trans gap (uw.before (Nat.zero_le _) (Nat.zero_le _))))) j₀
  have js := act_strict jr gap
  have st := Nat.lt_trans js (act_strict (Nat.lt_of_le_of_lt
    (act_mono (Nat.le_of_lt (uw.before (Nat.zero_le _) (Nat.zero_le _)))) j₀)
    (uw.before (Nat.zero_le _) (Nat.zero_le _)))
  have e (i : Nat) (hi : i ≤ r) : image s j W i = image s k U i := by
    unfold image k
    rw [act_comp, w.agree i hi]
  have e₀ : act s j (W 0) = act s k (U 0) := e 0 (Nat.zero_le _)
  have hf : Fix s l (act s j (U 0)) := fix_lift (Nat.le_of_lt (uv.src.lt (Nat.zero_le _))) w.fix j
  have v := src.map hj jr
  have ztop : act s l ((d.shift M j).PO b) < act s j (W 0) := by
    change act s l (act s j (d.PO b)) < _
    rw [hf _ js]; exact st
  have eq : (d.shift M j).shift M l = d.shift M k := by
    rw [src.compose hj hl (Nat.lt_trans ztop j₀), comp_intertwine]
  have g := cl k hk kt x y
  rw [← e₀, ← eq] at g
  have br := rb v hl (fun i hi => hf _ (Nat.lt_trans hi
    (Nat.lt_trans v.cut (Nat.lt_trans v.before js)))) ztop j₀ hx hy
  have same (i : Nat) (hi : i ≤ 1) := e i (Nat.le_trans hi hr₁)
  exact g hx hy (lo.congr (fr.cut hr₁) (f'.cut (by omega)) hx same lx)
    (lo.congr (fr.cut hr₁) (f'.cut (by omega)) hy same ly) (br.mpr ran)
    (a v fr st js (act_le _ _ _) hl hf e hx p)
    (c v fr st js (act_le _ _ _) hl hf e hx q)

theorem L0_fresh (src : Source.Valid M b d) (rb : RangeBack M L b range)
    (lo : Test L 1 low) (gap : d.PO b < U 0)
    (uv : Edge s H U V) (vw : Edge s H V W) (hr : 3 ≤ H)
    (cl : ∀ j, Row s (B H+1) j → act s j (V H) < s →
      ∀ x y, L.ok (act s j (U 0)) x → L.ok (act s j (U 0)) y →
      low x (image s j U) → low y (image s j U) → range (d.shift M j) x y →
      Read M L b N G (d.shift M j) x y (image s j U) →
      Read M L b N J (d.shift M j) x y (image s j U) → False) :
    L0 M L b N low range G J d W :=
  compressedPair (r := 2) src rb lo gap uv vw hr (by decide)
    relocateRead relocateRead cl

theorem D2_fresh (src : Source.Valid M b d) (rb : RangeBack M L b range)
    (lo : Test L 1 low) (gap : d.PO b < U 0)
    (uv : Edge s H U V) (vw : Edge s H V W) (hr : 4 ≤ H)
    (cl : ∀ j, Row s (B H+1) j → act s j (V H) < s →
      ∀ x y, L.ok (act s j (U 0)) x → L.ok (act s j (U 0)) y →
      low x (image s j U) → low y (image s j U) → range (d.shift M j) x y →
      Refuse M L b N G (d.shift M j) x y (image s j U) →
      Refuse M L b N J (d.shift M j) x y (image s j U) → False) :
    D2 M L b N low range G J d W :=
  compressedPair (r := 3) src rb lo gap uv vw hr (by decide)
    relocateRefuse relocateRefuse cl

end LTF.E
