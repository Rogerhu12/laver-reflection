import LT.Orbit

/-!
Numerical certificates for §1.5. Each cell stores a residue in [0,d) in
base d+1, in row major order. This differs from the positive representatives
of the manuscript. Both use zero as a *row index* for the last row once
the operation is normalized. The certificate checks all defining equations
and rules out positive zeros before the requested threshold.
-/

namespace Laver.Certificate

def pack (B : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w 0 + B * pack B (fun i => w (i+1)) n

def digit (B code i : Nat) := (code / B^i) % B

theorem pack_lt {B : Nat} (_hb : 0 < B) (w : Nat → Nat) (n : Nat)
    (hw : ∀ i, w i < B) : pack B w n < B^n := by
  induction n generalizing w with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ, Nat.mul_comm _ B]
    have h := Nat.mul_le_mul_left B (show pack B (fun i => w (i+1)) n + 1 ≤ B^n from
      ih (fun i => w (i+1)) (fun i => hw _))
    rw [Nat.mul_succ] at h
    have := hw 0
    omega

theorem pack_digit {B : Nat} (hb : 0 < B) (w : Nat → Nat) (n : Nat)
    (hw : ∀ i, w i < B) (i : Nat) (hi : i < n) : digit B (pack B w n) i = w i := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit, pack, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hw _)]
    | succ i =>
      rw [digit, pack, Nat.pow_succ, Nat.mul_comm (B^i), ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hw _), Nat.zero_add]
      exact ih (fun j => w (j+1)) (fun j => hw _) i (by omega)

def cell (d code a b : Nat) := digit (d+1) code (b + d*a)

def encode (s : Nat) : Nat :=
  let d := 2^s
  pack (d+1) (fun i => table s (i / d) (i % d)) (d*d)

theorem encode_lt (s : Nat) : encode s < (2^s+1)^(2^s*2^s) :=
  pack_lt (Nat.succ_pos _) _ _ (fun _ => Nat.lt_succ_of_lt (table_lt _ _ _))

theorem cell_encode {s a b : Nat} (ha : a < 2^s) (hb : b < 2^s) :
    cell (2^s) (encode s) a b = table s a b := by
  have hd := Nat.two_pow_pos s
  have hi : b + 2^s*a < 2^s*2^s := by
    have := Nat.mul_le_mul_left (2^s) (show a+1 ≤ 2^s from ha)
    rw [Nat.mul_succ] at this
    omega
  unfold cell encode
  dsimp only
  rw [pack_digit (Nat.succ_pos _) _ _ (fun _ => Nat.lt_succ_of_lt (table_lt _ _ _)) _ hi]
  rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hb, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- The graph of a digit in the language with +, ×, powers and <.
There is no division or remainder symbol in this graph. -/
def Digit (B code i x : Nat) : Prop :=
  x < B ∧ ∃ q, q < code+1 ∧ ∃ r, r < B^i ∧ code = r + B^i * (x + B*q)

theorem digit_iff {B : Nat} (hb : 0 < B) (code i x : Nat) :
    Digit B code i x ↔ digit B code i = x := by
  have hp := Nat.pow_pos (n:=i) hb
  constructor
  · rintro ⟨hx,q,_,r,hr,he⟩
    rw [digit, he, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · intro h
    subst x
    let t := code / B^i
    refine ⟨Nat.mod_lt _ hb, t / B, ?_, code % B^i, Nat.mod_lt _ hp, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
    · change code = code % B^i + B^i * (t % B + B * (t / B))
      rw [Nat.mod_add_div, Nat.mod_add_div]

def Cell (d code a b x : Nat) : Prop := Digit (d+1) code (b + d*a) x

theorem cell_iff (d code a b x : Nat) : Cell d code a b x ↔ cell d code a b = x :=
  digit_iff (Nat.succ_pos _) _ _ _

/-- These tests are stated with explicit bounded witnesses for all intermediate
values. They will be reified in a purely arithmetical bounded formula. -/
def Valid (d code : Nat) : Prop :=
  (∀ a, a < d → ∀ b, b < d → ∃ x, x < d ∧ Cell d code a b x) ∧
  (∀ a, a < d →
    (a+1 < d → Cell d code a 1 (a+1)) ∧ (a+1 = d → Cell d code a 1 0)) ∧
  (∀ a, a < d → ∀ b, b < d → ∀ c, c < d →
    ∃ x, x < d ∧ ∃ y, y < d ∧ ∃ z, z < d ∧ ∃ w, w < d ∧
      Cell d code b c x ∧ Cell d code a b y ∧ Cell d code a c z ∧
      Cell d code a x w ∧ Cell d code y z w)

def decode (s code a b : Nat) : Nat := cell (2^s) code (a % 2^s) (b % 2^s)

theorem valid_spec {s code : Nat} (hs : 0 < s) (h : Valid (2^s) code) :
    Spec s (decode s code) := by
  have hd := Nat.two_pow_pos s
  have ho := Nat.one_lt_two_pow (n:=s) (by omega)
  rcases h with ⟨small, first, ld'⟩
  constructor
  · intro a b
    obtain ⟨x,hx,he⟩ := small _ (Nat.mod_lt a hd) _ (Nat.mod_lt b hd)
    rw [decode, (cell_iff _ _ _ _ _).mp he]
    exact hx
  · intro a b; simp [decode]
  · intro a b; simp [decode]
  · intro a
    have ha := Nat.mod_lt a hd
    rw [decode, Nat.mod_eq_of_lt ho, ← Nat.mod_add_mod a (2^s) 1]
    by_cases e : a % 2^s + 1 = 2^s
    · rw [e, Nat.mod_self]
      exact (cell_iff _ _ _ _ _).mp ((first _ ha).2 e)
    have lt : a % 2^s + 1 < 2^s := by omega
    rw [Nat.mod_eq_of_lt lt]
    exact (cell_iff _ _ _ _ _).mp ((first _ ha).1 lt)
  · intro a b c
    obtain ⟨x,hx,y,hy,z,hz,w,_,ex,ey,ez,ew,ew'⟩ :=
      ld' _ (Nat.mod_lt a hd) _ (Nat.mod_lt b hd) _ (Nat.mod_lt c hd)
    simp only [cell_iff] at ex ey ez ew ew'
    unfold decode
    rw [ex, ey, ez, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz, ew, ew']

theorem valid_unique {s code : Nat} (hs : 0 < s) (h : Valid (2^s) code)
    {a b : Nat} (ha : a < 2^s) (hb : b < 2^s) :
    cell (2^s) code a b = table s a b := by
  have e : decode s code a b = table s a b := by rw [(valid_spec hs h).unique]
  rw [decode, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact e

theorem encode_valid {s : Nat} (hs : 0 < s) : Valid (2^s) (encode s) := by
  have ho := Nat.one_lt_two_pow (n:=s) (by omega)
  simp only [Valid, cell_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    exact ⟨_, table_lt _ _ _, cell_encode ha hb⟩
  · intro a ha
    rw [cell_encode ha ho, table_one]
    constructor
    · exact fun h => Nat.mod_eq_of_lt h
    · intro h; rw [h, Nat.mod_self]
  · intro a ha b hb c hc
    refine ⟨table s b c, table_lt _ _ _, table s a b, table_lt _ _ _,
      table s a c, table_lt _ _ _, table s a (table s b c), table_lt _ _ _,
      cell_encode hb hc, cell_encode ha hb, cell_encode ha hc,
      cell_encode ha (table_lt _ _ _), ?_⟩
    rw [cell_encode (table_lt _ _ _) (table_lt _ _ _), ld s a b c]

def Cert (k s code : Nat) : Prop :=
  0 < s ∧ code < (2^s+1)^(2^s*2^s) ∧ Valid (2^s) code ∧
    ¬ 2^s < 2^k ∧ ∀ i, i < 2^k → 0 < i → ¬ Cell (2^s) code 1 i 0

theorem cert_sound {k s code : Nat} (h : Cert k s code) : 1 ≤ s ∧ 2^k ≤ period s := by
  rcases h with ⟨hs, _, hv, hk, hn⟩
  refine ⟨hs, ?_⟩
  by_cases hp : period s < 2^k
  · have he : period s < 2^s := by omega
    have ht := hn (period s) hp (period_spec s 1).pos
    rw [cell_iff, valid_unique hs hv (Nat.one_lt_two_pow (by omega)) he] at ht
    exact False.elim (ht (period_spec s 1).at_p)
  omega

theorem cert_complete {k s : Nat} (hs : 1 ≤ s) (hk : 2^k ≤ period s) :
    Cert k s (encode s) := by
  have hl : period s ≤ 2^s := Nat.le_of_dvd (Nat.two_pow_pos _) (rowPeriod_dvd _ _)
  refine ⟨hs, encode_lt _, encode_valid hs, by omega, ?_⟩
  intro i hi hpos
  rw [cell_iff, cell_encode (Nat.one_lt_two_pow (by omega)) (by omega : i < 2^s)]
  exact (period_spec s 1).before _ hpos (Nat.lt_of_lt_of_le hi hk)

theorem cert_iff (k s : Nat) : (∃ code, Cert k s code) ↔ 1 ≤ s ∧ 2^k ≤ period s := by
  constructor
  · rintro ⟨_, h⟩; exact cert_sound h
  · rintro ⟨hs, hk⟩; exact ⟨_, cert_complete hs hk⟩

theorem LT_iff_cert : LT ↔ ∀ k, ∃ s code, Cert k s code := by
  unfold LT
  simp only [cert_iff]

end Laver.Certificate
