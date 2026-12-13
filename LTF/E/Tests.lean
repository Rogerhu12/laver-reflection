import LTF.E.Slots

namespace LTF.E
open Laver Laver.Columns

variable {s h r H j m : Nat} {S T U B : Col} {X Y : Type} {x : X}

/-- Validity is imposed only on the prefix being inspected. -/
structure Front (s h r : Nat) (T : Col) : Prop extends Good s r T where
  start : h ≤ T 0

theorem Front.cut (a : Front s h H T) (hr : r ≤ H) : Front s h r T :=
  ⟨a.toGood.cut hr, a.start⟩

theorem Front.map (a : Front s h r T) (hj : act s j (T r) < s) :
    Front s h r (image s j T) :=
  ⟨a.toGood.map hj, Nat.le_trans a.start
    (act_ge (Nat.le_of_lt (a.lt (Nat.zero_le r))) j)⟩

theorem Front.base (a : Front s h r T) : h ≤ s :=
  Nat.le_trans a.start (Nat.le_of_lt (a.lt (Nat.zero_le _)))

theorem frontOf (a : Edge s H B T) : Front s (B H + 1) H T :=
  ⟨a.dst, a.sep⟩

/-- Increasing only the final entry, with extension of the argument at rank zero. -/
structure Test (P : Slots s h X) (r : Nat) (A : X → Col → Prop) : Prop where
  move : ∀ {T x j}, Front s h r T → P.ok (T 0) x → Row s h j →
    act s j (T r) < s → A x T → A (P.push j (act s j (T 0)) x) (image s j T)
  raise : ∀ {S T x}, Front s h r S → Front s h r T → P.ok (S 0) x →
    (∀ i, i < r → S i = T i) → S r ≤ T r → A x S → A (P.push 0 (T 0) x) T

variable {P : Slots s h X} {Q : Slots s h Y} {A D : X → Col → Prop}

theorem Test.congr (a : Test P r A) (hs : Front s h r S) (ht : Front s h r T)
    (hx : P.ok (S 0) x) (eq : ∀ i, i ≤ r → S i = T i) (ha : A x S) : A x T := by
  have hh := a.raise hs ht hx (fun i hi => eq i (Nat.le_of_lt hi)) (Nat.le_of_eq (eq r (Nat.le_refl _))) ha
  rw [← eq 0 (Nat.zero_le _), P.unit hx] at hh
  exact hh

theorem Test.both (a : Test P r A) (d : Test P r D) :
    Test P r (fun x T => A x T ∧ D x T) :=
  ⟨fun hs hx hj ht u => ⟨a.move hs hx hj ht u.1, d.move hs hx hj ht u.2⟩,
   fun hs ht hx he hl u => ⟨a.raise hs ht hx he hl u.1, d.raise hs ht hx he hl u.2⟩⟩

theorem Test.weaken (a : Test P r A) (hr : r ≤ H) : Test P H A := by
  rcases Nat.lt_or_eq_of_le hr with hl | he
  · constructor
    · intro S x j hs hx hj ht u
      exact a.move (hs.cut hr) hx hj (Nat.lt_of_le_of_lt (act_mono
        (hs.mono hr (Nat.le_refl H))) ht) u
    · intro S T x hs ht hx he _ u
      rw [← he 0 (by omega), P.unit hx]
      exact a.congr (hs.cut hr) (ht.cut hr) hx (fun i hi => he i (by omega)) u
  · exact he ▸ a

/-- Uniform transport also works with a widened final entry at the source.
The edge's original top can be much smaller than the widened entry. -/
theorem Test.wide (a : Test P r A) (hr : r ≤ H) (e : Edge s H S T)
    (hs : h ≤ S 0) (hu : Front s h r U) (he : ∀ i, i < r → U i = S i)
    (hw : U r < T 0) (hx : P.ok (U 0) x) (ha : A x U) : A (P.push 0 (T 0) x) T := by
  have ht : Front s h r T := ⟨e.dst.cut hr, Nat.le_trans hs
    (Nat.le_of_lt (e.before (Nat.zero_le _) (Nat.zero_le _)))⟩
  cases r with
  | zero => exact a.raise hu ht hx (by intro i hi; omega) (Nat.le_of_lt hw) ha
  | succ n =>
    obtain ⟨q,w⟩ := e.atPos n hr
    have hq : Row s h q := ⟨w.small, fun i hi => w.fix i (Nat.lt_of_lt_of_le hi hs)⟩
    have hq₀ : act s q (U 0) = T 0 := by rw [he 0 (by omega), w.agree 0 (Nat.zero_le _)]
    have hq₁ : act s q (U (n+1)) ≤ T (n+1) := Nat.le_trans
      (act_mono (Nat.le_trans (Nat.le_of_lt hw)
        (ht.mono (Nat.zero_le n) (Nat.le_succ _)))) w.guard
    have small := Nat.lt_of_le_of_lt hq₁ ht.top
    have u := a.move hu hx hq small ha
    have hy : P.ok (image s q U 0) (P.push q (act s q (U 0)) x) :=
      P.valid hx hq (Nat.le_refl _) (hu.map small |>.lt (Nat.zero_le _))
    have ht₀ := ht.lt (Nat.zero_le _)
    have y := a.raise (hu.map small) ht hy (by
      intro i hi
      unfold image
      rw [he i hi, w.agree i (by omega)]) hq₁ u
    have hf : Fix s q (U 0) := by rw [he 0 (by omega)]; exact w.fix
    rw [hq₀, P.fixed hx hq hf (Nat.le_of_eq hq₀) ht₀,
      P.unit (P.extOk hx ht.base (Nat.le_trans
        (hu.mono (Nat.zero_le _) (Nat.le_refl _)) (Nat.le_of_lt hw)) ht₀)] at y
    exact y

theorem Test.edge (a : Test P r A) (hr : r ≤ H) (e : Edge s H S T)
    (hs : h ≤ S 0) (hx : P.ok (S 0) x) (ha : A x S) : A (P.push 0 (T 0) x) T :=
  a.wide hr e hs ⟨e.src.cut hr, hs⟩ (fun _ _ => rfl) (e.before hr (Nat.zero_le _)) hx ha

/-- The fresh tuple y is chosen at the image time. Its eligibility, if required,
is tested by the body, not assumed of every point in the slot domain. -/
def command (P : Slots s h X) (Q : Slots s h Y) (r : Nat)
    (body : X × Y → Col → Prop) (x : X) (T : Col) : Prop :=
  ∀ j, Row s h j → act s j (T (r+1)) < s → ∀ y, Q.ok (act s j (T 0)) y →
    ¬ body (P.push j (act s j (T 0)) x, y) (image s j T)

variable {body : X × Y → Col → Prop}

theorem command_test (a : Test (P.prod Q) r body) : Test P (r+1) (command P Q r body) := by
  constructor
  · intro T x k ht hx hk hkt hc j hj hjt y hy b
    have hkt₀ : act s k (T 0) < s := (ht.map hkt).lt (Nat.zero_le _)
    have hjt₀ : act s j (act s k (T 0)) < s := ((ht.map hkt).map hjt).lt (Nat.zero_le _)
    have f := hc (comp s j k) (hj.comp hk) (by rw [act_comp]; exact hjt) y
    rw [act_comp, image_comp] at f
    unfold image at b hy
    rw [P.mul hx hk (Nat.le_refl _) hkt₀ hj (Nat.le_refl _) hjt₀] at b
    exact f hy b
  · intro S T x hs ht hx he hl hc j hj hjt y hy b
    have e := he 0 (Nat.zero_lt_succ _)
    rw [← e, P.unit hx, e] at b
    have hjs := Nat.lt_of_le_of_lt (act_mono hl) hjt
    have f := hc j hj hjs y
    rw [e] at f
    apply f hy
    apply a.congr ((ht.map hjt).cut (Nat.le_succ _)) ((hs.map hjs).cut (Nat.le_succ _))
    · refine ⟨?_, hy⟩
      rw [e] at hx
      exact P.valid hx hj (Nat.le_refl _) ((ht.map hjt).lt (Nat.zero_le _))
    · intro i hi
      unfold image
      rw [he i (by omega)]
    · exact b

theorem instance_clash {y : Y} (a : Test (P.prod Q) r body) (ht : Front s h (r+1) T)
    (hx : P.ok (T 0) x) (hy : Q.ok (T 0) y) (hc : command P Q r body x T)
    (b : body (x,y) T) : False := by
  have f := hc 0 (Row.id ht.base) (by rw [act_zero (Nat.le_of_lt ht.top)]; exact ht.top) y
  rw [act_zero (Nat.le_of_lt (ht.lt (Nat.zero_le _))), P.unit hx] at f
  apply f hy
  exact a.congr (ht.cut (Nat.le_succ _)) ((ht.map
    (show act s 0 (T (r+1)) < s by rw [act_zero (Nat.le_of_lt ht.top)]; exact ht.top)).cut
    (Nat.le_succ _)) ⟨hx, hy⟩ (fun i hi => (act_zero (Nat.le_of_lt (ht.lt (by omega)))).symm) b

end LTF.E
