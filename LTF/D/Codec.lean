import LTF.D.Trial

/-! A prefix codec. No access past the last encoded coordinate is required. -/
namespace LTF.D.Code

open Laver Laver.Columns

def cons (a b : Nat) := 2^a * (2*b + 1)
def hd (z : Nat) := v z z
def tl (z : Nat) := z / 2^(hd z) / 2

theorem lt_cons (a b : Nat) : a < cons a b := by
  have h := Nat.mul_le_mul_left (2^a) (show 1 ≤ 2*b+1 by omega)
  rw [Nat.mul_one] at h
  have hp (n : Nat) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  exact Nat.lt_of_lt_of_le (hp a) h

theorem tail_lt (a b : Nat) : b < cons a b := by
  have h := Nat.mul_le_mul_right (2*b+1) (show 1 ≤ 2^a from Nat.two_pow_pos a)
  rw [Nat.one_mul] at h
  exact Nat.lt_of_lt_of_le (by omega : b < 2*b+1) h

@[simp] theorem hd_cons (a b : Nat) : hd (cons a b) = a := by
  have ha := lt_cons a b
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro h
    have hh : a + 1 ≤ hd (cons a b) := by omega
    have d := (le_v ha (cons a b)).mp hh
    rw [Nat.pow_succ, cons] at d
    obtain ⟨u,hu⟩ := d
    rw [Nat.mul_assoc] at hu
    have dd := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hu
    omega
  · exact (le_v (Nat.le_of_lt ha) _).mpr ⟨2*b+1,rfl⟩

@[simp] theorem tl_cons (a b : Nat) : tl (cons a b) = b := by
  rw [tl, hd_cons, cons, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
  omega

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => cons (f 0) (pack k (fun i => f (i+1)))

def read (z : Nat) : Nat → Nat
  | 0 => hd z
  | k+1 => read (tl z) k

theorem read_pack {i k : Nat} (hi : i < k) (f : Nat → Nat) :
    read (pack k f) i = f i := by
  induction k generalizing i f with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rw [pack, read, hd_cons]
    | succ i =>
      rw [pack, read, tl_cons]
      exact ih (i := i) (f := fun j => f (j+1)) (by omega)

def cell (c : Cell) :=
  cons c.p (pack 6 fun i => if h : i < 6 then c.a ⟨i,h⟩ else 0)

def asCell (z : Nat) : Cell := ⟨hd z, fun i => read (tl z) i.val⟩

@[simp] theorem asCell_cell (c : Cell) : asCell (cell c) = c := by
  have h : (fun i : Fin 6 =>
      read (pack 6 fun j => if hj : j < 6 then c.a ⟨j,hj⟩ else 0) i.val) = c.a := by
    funext i
    rw [read_pack i.isLt]
    simp [i.isLt]
  unfold asCell cell
  rw [hd_cons, tl_cons, h]

def pathCode (H len : Nat) (T : Nat → Col) :=
  pack (len+1) (fun j => pack (H+1) (T j))

/-- Extend a stored column by its last coordinate. This preserves the
whole-function equality required by Sync.move without storing any tail. -/
def asPath (H z : Nat) (j : Nat) : Col := fun i => read (read z j) (min i H)

def clip (H : Nat) (T : Nat → Col) (j : Nat) : Col := fun i => T j (min i H)

theorem path_at {H len j : Nat} (hj : j ≤ len) (T : Nat → Col) :
    asPath H (pathCode H len T) j = clip H T j := by
  funext i
  unfold asPath pathCode clip
  rw [read_pack (Nat.lt_succ_of_le hj), read_pack (Nat.lt_succ_of_le (Nat.min_le_right i H))]

variable {s H len P : Nat} {B S T U V : Col}

def Same (H : Nat) (S U : Col) := ∀ i, i ≤ H → S i = U i

theorem good_copy (h : Good s H S) (hu : Same H S U) : Good s H U := by
  refine ⟨by rw [← hu H (Nat.le_refl _)]; exact h.top, ?_⟩
  intro i j hi hj
  rw [← hu i (Nat.le_trans (Nat.le_of_lt hi) hj), ← hu j hj]
  exact h.strict i j hi hj

theorem edge_copy (h : Edge s H S T) (hu : Same H S U) (hv : Same H T V) :
    Edge s H U V := by
  refine ⟨good_copy h.src hu, good_copy h.dst hv, ?_, ?_⟩
  · rw [← hu H (Nat.le_refl _), ← hv 0 (Nat.zero_le _)]
    exact h.sep
  · intro r hr
    obtain ⟨q,w⟩ := h.atPos r hr
    refine ⟨q,w.small,?_,?_,?_⟩
    · rw [← hu 0 (Nat.zero_le _)]
      exact w.fix
    · intro i hi
      have hiH := Nat.le_trans hi (Nat.le_of_lt hr)
      rw [← hu i hiH, ← hv i hiH]
      exact w.agree i hi
    · rw [← hv r (Nat.le_of_lt hr), ← hv (r+1) hr]
      exact w.guard

variable {c d : Cell} {base : Nat}

theorem eligible_copy (hH : 6 ≤ H) (h : Eligible s base T c) (hv : Same H T V) :
    Eligible s base V c := by
  obtain ⟨q,w⟩ := h
  refine ⟨q,w.allowed,w.fixed,?_,?_⟩
  · intro i
    exact (w.hit i).trans (hv i.val (Nat.le_trans (Nat.le_of_lt i.isLt) hH))
  · rw [← hv 5 (by omega), ← hv 6 hH]
    exact w.guard

theorem pair_copy (hH : 6 ≤ H) (h : PairAt s base P T c d) (hv : Same H T V) :
    PairAt s base P V c d := by
  refine ⟨?_,?_,eligible_copy hH h.source hv,eligible_copy hH h.target hv,
    h.strict,h.fixed,h.transport⟩
  · rw [← hv 0 (Nat.zero_le _)]
    exact h.left
  · rw [← hv 0 (Nat.zero_le _)]
    exact h.right

variable {path : Nat → Col} {a : Nat}

theorem same_path (H : Nat) {i : Nat} (hi : i ≤ len) (T : Nat → Col) :
    Same H (T i) (asPath H (pathCode H len T) i) := by
  intro j hj
  rw [path_at hi, clip, Nat.min_eq_left hj]

theorem sync_copy (h : Sync s H len B P path) :
    Sync s H len B P (asPath H (pathCode H len path)) := by
  refine ⟨h.row,h.member,?_,?_,?_⟩
  · intro i hi
    exact edge_copy (h.usable i hi) (fun _ _ => rfl) (same_path H hi path)
  · intro i hi
    exact edge_copy (h.edges i hi) (same_path H (Nat.le_of_lt hi) path)
      (same_path H (i := i+1) hi path)
  · intro i hi
    rw [path_at (Nat.le_of_lt hi), path_at (j := i+1) hi]
    funext k
    exact congrFun (h.move i hi) (min k H)

/-- Stored fields in order: level, row P, path of columns, left cell, right cell.
The external arguments H and len determine the active prefix. The orbit row is 1. -/
def encode (s H len P : Nat) (path : Nat → Col) (c d : Cell) : Nat :=
  cons s (cons P (cons (pathCode H len path) (cons (cell c) (cons (cell d) 0))))

def Valid (H len z : Nat) : Prop :=
  let s := hd z
  let P := hd (tl z)
  let T := asPath H (hd (tl (tl z)))
  let c := asCell (hd (tl (tl (tl z))))
  let d := asCell (hd (tl (tl (tl (tl z)))))
  Trial s H len 1 P T c d ∧ Admits s H 1 T 0

theorem valid_encode (t : Trial s H len 1 P path c d) :
    Valid H len (encode s H len P path c d) := by
  have t' : Trial s H len 1 P (asPath H (pathCode H len path)) c d :=
    ⟨t.level,t.nonzero,t.row,t.height,t.length,t.fits,t.orbit,sync_copy t.chain,
      pair_copy t.height t.cells (same_path H (Nat.zero_le len) path)⟩
  simp only [Valid, encode, hd_cons, tl_cons, asCell_cell]
  exact ⟨t',t'.zero⟩

theorem LT_code (lt : Laver.LT) (hl : 1 ≤ len) (hh : 6 ≤ H) (hf : len ≤ H) :
    ∃ z, Valid H len z := by
  obtain ⟨s,P,C,t,_⟩ := LT_trial_at lt hl hh hf
  exact ⟨_,valid_encode t⟩

end LTF.D.Code
