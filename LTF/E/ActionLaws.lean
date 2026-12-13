import LTF.E.Domain
import LTF.A.ArithmeticNum

/-! Row graphs in a model of PA. The unsaturated part of the action
is determined by the actual table digit and its two-adic valuation. -/

namespace LTF.E.Coded.PAQuery
open LTF.A.Model
open Laver.Arith (Term Form cellF)
open LTF.D.Internal (two readF actionF valueF dividesF fixesF fixBody below)
variable {R : Type} [Ops R] {s M : R} {n : Nat}

/-- The code M uses radix 2^s + 1 and row stride 2^s. -/
def Entry (s M q p z : R) : Prop :=
  Digit (S (pow (num 2) s)) M (add p (mul (pow (num 2) s) q)) z

def Act (s M q i j : R) : Prop :=
  lt i s ∧ ∃ z, Entry s M q (pow (num 2) i) z ∧ lt j s ∧
    (∃ t, z = mul (pow (num 2) j) t) ∧ ¬ ∃ t, z = mul (pow (num 2) (S j)) t

section Semantics

theorem sat_entry (ρ : Fin n → R) (s M q p z : Term n) :
    sat ρ (cellF (two s) M q p z).toForm ↔
      Entry (val ρ s) (val ρ M) (val ρ q) (val ρ p) (val ρ z) :=
  sat_read ρ (Laver.Arith.next (two s)) M (.add p (.mul (two s) q)) z

theorem sat_action (ρ : Fin n → R) (s M q i j : Term n) :
    sat ρ (actionF s M q i j) ↔
      Act (val ρ s) (val ρ M) (val ρ q) (val ρ i) (val ρ j) := by
  rw [actionF,sat_and,sat,sat_ex,Act]
  apply and_congr Iff.rfl
  apply exists_congr
  intro z
  rw [sat_and,sat_entry]
  simp only [valueF, dividesF, sat_and, sat_ex, sat, two, Laver.Arith.next,
    val, val_lift, ext_zero]
  <;> rfl

theorem sat_fixes (ρ : Fin n → R) (s M q c : Term n) :
    sat ρ (fixesF s M q c) ↔
      ∀ j, lt j (val ρ c) → Act (val ρ s) (val ρ M) (val ρ q) j j := by
  simp only [fixesF,below,fixBody,sat,sat_action,val_lift,val,ext_zero]

private theorem dp_five
    {P : R → R → R → R → R → Prop}
    (F : ∀ {m : Nat}, Term m → Term m → Term m → Term m → Term m → Form m)
    (spec : ∀ {m : Nat} (ρ : Fin m → R) (a b c d f : Term m),
      sat ρ (F a b c d f) ↔ P (val ρ a) (val ρ b) (val ρ c) (val ρ d) (val ρ f))
    {a b c d f : (Fin n → R) → R} (ha : DT a) (hb : DT b)
    (hc : DT c) (hd : DT d) (hf : DT f) :
    DP (fun e => P (a e) (b e) (c e) (d e) (f e)) := by
  obtain ⟨l₀,u₀⟩ := ha
  obtain ⟨l₁,u₁⟩ := hb
  obtain ⟨l₂,u₂⟩ := hc
  obtain ⟨l₃,u₃⟩ := hd
  obtain ⟨l₄,u₄⟩ := hf
  refine ⟨l₀ ++ (l₁ ++ (l₂ ++ (l₃ ++ l₄))),fun ρ h => ?_⟩
  obtain ⟨x,hx⟩ := u₀ ρ h.left
  obtain ⟨y,hy⟩ := u₁ ρ h.right.left
  obtain ⟨z,hz⟩ := u₂ ρ h.right.right.left
  obtain ⟨v,hv⟩ := u₃ ρ h.right.right.right.left
  obtain ⟨w,hw⟩ := u₄ ρ h.right.right.right.right
  refine ⟨F x y z v w,fun e => ?_⟩
  rw [spec,hx,hy,hz,hv,hw]

theorem dpAct {q i j : (Fin n → R) → R} (hq : DT q) (hi : DT i) (hj : DT j) :
    DP (fun e => Act s M (q e) (i e) (j e)) :=
  dp_five (P := Act) actionF sat_action (dt_const s) (dt_const M) hq hi hj

theorem dpEntry {q p z : (Fin n → R) → R} (hq : DT q) (hp : DT p) (hz : DT z) :
    DP (fun e => Entry s M (q e) (p e) (z e)) :=
  dp_five (P := Entry) (fun s M q p z => (cellF (two s) M q p z).toForm)
    sat_entry (dt_const s) (dt_const M) hq hp hz

end Semantics

/-- Table identities used by the geometric constructions. The two
arithmetic graphs specify the interpretation on all legal entries.
Existence of such operations has to be supplied from the table checker. -/
structure ActionLaws (s M : R) where
  act : R → R → R
  star : R → R → R
  act_def : ∀ {q : R}, lt q (pow (num 2) s) → ∀ i j, Act s M q i j ↔ lt i s ∧ lt j s ∧ act q i = j
  star_def : ∀ {q p : R}, lt q (pow (num 2) s) → lt p (pow (num 2) s) → ∀ z, Entry s M q p z ↔ star q p = z
  star_lt : ∀ q p, lt (star q p) (pow (num 2) s)
  act_mono : ∀ {q i j}, le i j → le (act q i) (act q j)
  act_strict : ∀ {q i j}, lt (act q i) s → lt i j → lt (act q i) (act q j)
  act_ge : ∀ {i}, le i s → ∀ q, le i (act q i)
  act_zero : ∀ {i}, le i s → act (num 0) i = i
  act_intertwine : ∀ q p i, act (star q p) (act q i) = act q (act p i)
  fix_lift : ∀ {q i}, le i s → (∀ j, lt j i → act q j = j) → ∀ p j, lt j (act p i) → act (star p q) j = j

variable [IsPA R]

/-- A row fixing an initial segment has no other preimage of any point
in that segment. Only strict increase at the smaller argument is used. -/
theorem ActionLaws.fiber (L : ActionLaws s M) {w c j u : R}
    (hf : ∀ i, lt i c → Act s M w i i)
    (hw : lt w (pow (num 2) s)) (hj : lt j c) :
    L.act w u = j ↔ u = j := by
  obtain ⟨js,_,fj⟩ := (L.act_def hw j j).mp (hf j hj)
  refine ⟨fun e => ?_, fun e => by rw [e]; exact fj⟩
  rcases lt_trichotomy u j with a | a | a
  · have bad := L.act_strict (q := w) (i := u) (by rwa [e]) a
    rw [e,fj] at bad
    exact (lt_irrefl _ bad).elim
  · exact a
  · have bad := L.act_strict (q := w) (i := j) (by rwa [fj]) a
    rw [e,fj] at bad
    exact (lt_irrefl _ bad).elim

/-- For a prescribed answer below the cut, a left product by a
fixing row gives precisely the original action graph. The input bound
by the cut follows from either action, even in a nonstandard model. -/
theorem ActionLaws.cancel (L : ActionLaws s M) {P w c i j : R}
    (hp : lt P (pow (num 2) s)) (hw : lt w (pow (num 2) s))
    (hf : ∀ z, lt z c → Act s M w z z) (hj : lt j c) :
    Act s M (L.star w P) i j ↔ Act s M P i j := by
  rw [L.act_def (L.star_lt w P), L.act_def hp]
  by_cases hi : lt i c
  · have fi := ((L.act_def hw i i).mp (hf i hi)).2.2
    have e := L.act_intertwine w P i
    rw [fi] at e
    rw [e, L.fiber hf hw hj]
  · have bad (q : R) (h : lt i s ∧ lt j s ∧ L.act q i = j) : False := by
      have leij := L.act_ge (le_of_lt h.1) q
      rw [h.2.2] at leij
      exact hi (lt_of_le_of_lt leij hj)
    exact iff_of_false (bad _) (bad _)

end LTF.E.Coded.PAQuery
