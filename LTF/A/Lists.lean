import Std

/-!
# Finite lists in the standard natural numbers

This module is external arithmetic. In particular, a Lean equation here
does not add a computation rule to the object calculus. Indices start at
zero. An absent entry reads as zero, and writing past the end does nothing.
-/

namespace LTF.A.Code

def cons (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem fst_lt_cons (a b : Nat) : a < cons a b :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem snd_lt_cons (a b : Nat) : b < cons a b :=
  Nat.lt_of_lt_of_le (show b < 2 * b + 1 by omega)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem cons_pos (a b : Nat) : 0 < cons a b :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (fst_lt_cons a b)

@[simp] theorem cons_ne_zero (a b : Nat) : cons a b ≠ 0 :=
  Nat.ne_of_gt (cons_pos a b)

theorem cons_zero_left (b : Nat) : cons 0 b = 2 * b + 1 := by simp [cons]

theorem cons_succ_left (a b : Nat) : cons (a+1) b = 2 * cons a b := by
  simp only [cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

/-- Count divisions by two down to the odd part, recording half that odd
part rounded down. The empty code returns zeros by convention. -/
def uncons (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0)
  else if n % 2 = 0 then
    let p := uncons (n / 2)
    (p.1 + 1, p.2)
  else (0, n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def head (n : Nat) := (uncons n).1
def tail (n : Nat) := (uncons n).2

@[simp] theorem uncons_zero : uncons 0 = (0, 0) := by rw [uncons]; simp
@[simp] theorem head_zero : head 0 = 0 := by simp [head]
@[simp] theorem tail_zero : tail 0 = 0 := by simp [tail]

@[simp] theorem uncons_cons (a b : Nat) : uncons (cons a b) = (a,b) := by
  induction a with
  | zero =>
    rw [uncons, dite_eq_right (cons_ne_zero _ _), cons_zero_left, ite_eq_right (by omega)]
    congr 1
    omega
  | succ a ih =>
    rw [uncons, dite_eq_right (cons_ne_zero _ _), cons_succ_left, ite_eq_left (by omega),
      show 2 * cons a b / 2 = cons a b by omega, ih]

@[simp] theorem head_cons (a b : Nat) : head (cons a b) = a := by simp [head]
@[simp] theorem tail_cons (a b : Nat) : tail (cons a b) = b := by simp [tail]

theorem cons_head_tail {n : Nat} (h : n ≠ 0) : cons (head n) (tail n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold head tail
    rw [uncons, dite_eq_right h]
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he]
      change cons (head (n/2) + 1) (tail (n/2)) = n
      rw [cons_succ_left, ih (n/2) (by omega) (by omega)]
      omega
    · rw [ite_eq_right he]
      change cons 0 (n/2) = n
      rw [cons_zero_left]
      omega

theorem head_lt {n : Nat} (h : n ≠ 0) : head n < n :=
  Nat.lt_of_lt_of_eq (fst_lt_cons _ _) (cons_head_tail h)

theorem tail_lt {n : Nat} (h : n ≠ 0) : tail n < n :=
  Nat.lt_of_lt_of_eq (snd_lt_cons _ _) (cons_head_tail h)

@[simp] theorem cons_inj {a b c d : Nat} : cons a b = cons c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg head h, by simpa using congrArg tail h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def pack : List Nat → Nat
  | [] => 0
  | a :: xs => cons a (pack xs)

def unpack (n : Nat) : List Nat :=
  if _h : n = 0 then [] else head n :: unpack (tail n)
termination_by n
decreasing_by exact tail_lt _h

@[simp] theorem pack_nil : pack [] = 0 := rfl
@[simp] theorem pack_cons (a : Nat) (xs : List Nat) :
    pack (a :: xs) = cons a (pack xs) := rfl

@[simp] theorem unpack_zero : unpack 0 = [] := by rw [unpack]; simp

@[simp] theorem unpack_cons (a b : Nat) : unpack (cons a b) = a :: unpack b := by
  rw [unpack, dite_eq_right (cons_ne_zero _ _), head_cons, tail_cons]

@[simp] theorem unpack_pack (xs : List Nat) : unpack (pack xs) = xs := by
  induction xs <;> simp [*]

@[simp] theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    · rw [unpack, dite_eq_right h, pack_cons, ih _ (tail_lt h), cons_head_tail h]

theorem pack_inj {xs ys : List Nat} : pack xs = pack ys ↔ xs = ys :=
  ⟨fun h => by simpa using congrArg unpack h, congrArg pack⟩

theorem unpack_inj {m n : Nat} : unpack m = unpack n ↔ m = n :=
  ⟨fun h => by simpa using congrArg pack h, congrArg unpack⟩

def length (n : Nat) := (unpack n).length
def get (n i : Nat) := (unpack n).getD i 0
def set (n i x : Nat) := pack ((unpack n).set i x)
def drop (n i : Nat) := pack ((unpack n).drop i)

@[simp] theorem length_zero : length 0 = 0 := by simp [length]
@[simp] theorem length_cons (a b : Nat) : length (cons a b) = length b + 1 := by
  simp [length]
@[simp] theorem length_pack (xs : List Nat) : length (pack xs) = xs.length := by
  simp [length]

@[simp] theorem get_zero (i : Nat) : get 0 i = 0 := by simp [get]
@[simp] theorem get_cons_zero (a b : Nat) : get (cons a b) 0 = a := by simp [get]
@[simp] theorem get_cons_succ (a b i : Nat) : get (cons a b) (i+1) = get b i := by
  simp [get]
@[simp] theorem get_pack (xs : List Nat) (i : Nat) : get (pack xs) i = xs.getD i 0 := by
  simp [get]

theorem get_pack_lt (xs : List Nat) (i : Nat) (h : i < xs.length) :
    get (pack xs) i = xs[i] := by
  rw [get_pack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem get_out_of_bounds {n i : Nat} (h : length n ≤ i) : get n i = 0 := by
  rw [get, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

@[simp] theorem set_zero (i x : Nat) : set 0 i x = 0 := by simp [set]
@[simp] theorem set_cons_zero (a b x : Nat) : set (cons a b) 0 x = cons x b := by
  simp [set]
@[simp] theorem set_cons_succ (a b i x : Nat) :
    set (cons a b) (i+1) x = cons a (set b i x) := by simp [set]
@[simp] theorem set_pack (xs : List Nat) (i x : Nat) :
    set (pack xs) i x = pack (xs.set i x) := by simp [set]
@[simp] theorem length_set (n i x : Nat) : length (set n i x) = length n := by
  simp [set, length]

theorem set_out_of_bounds {n i : Nat} (x : Nat) (h : length n ≤ i) :
    set n i x = n := by
  rw [set, List.set_eq_of_length_le h, pack_unpack]

theorem get_set_eq {n i : Nat} (x : Nat) (h : i < length n) : get (set n i x) i = x := by
  simp [get, set, List.getD_eq_getElem?_getD, show i < (unpack n).length from h]

theorem get_set_ne (n x : Nat) {i j : Nat} (h : i ≠ j) :
    get (set n i x) j = get n j := by
  simp [get, set, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

@[simp] theorem set_set (n i x y : Nat) : set (set n i x) i y = set n i y := by
  simp [set, List.set_set]

theorem set_comm (n x y : Nat) {i j : Nat} (h : i ≠ j) :
    set (set n i x) j y = set (set n j y) i x := by
  simp only [set, unpack_pack, List.set_comm x y h]

@[simp] theorem drop_zero (n : Nat) : drop n 0 = n := by simp [drop]
@[simp] theorem drop_cons_succ (a b i : Nat) : drop (cons a b) (i+1) = drop b i := by
  simp [drop]
@[simp] theorem length_drop (n i : Nat) : length (drop n i) = length n - i := by
  simp [drop, length]
theorem get_drop (n i j : Nat) : get (drop n i) j = get n (i+j) := by
  simp [get, drop, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Induct on the decoded list, quantifying over *all* codes. -/
theorem listInduction {P : Nat → Prop} (nil : P 0)
    (step : ∀ a b, P b → P (cons a b)) (n : Nat) : P n := by
  rw [← pack_unpack n]
  induction unpack n with
  | nil => exact nil
  | cons a xs ih => exact step a (pack xs) ih

theorem length_le (n : Nat) : length n ≤ n := by
  induction n using listInduction with
  | nil => simp
  | step a b ih =>
    rw [length_cons]
    exact Nat.le_trans (Nat.succ_le_succ ih) (snd_lt_cons a b)

@[simp] theorem length_eq_zero (n : Nat) : length n = 0 ↔ n = 0 := by
  induction n using listInduction <;> simp

theorem get_lt {n : Nat} (h : n ≠ 0) (i : Nat) : get n i < n := by
  induction n using listInduction generalizing i with
  | nil => contradiction
  | step a b ih =>
    cases i with
    | zero => rw [get_cons_zero]; exact fst_lt_cons a b
    | succ i =>
      rw [get_cons_succ]
      by_cases hb : b = 0
      · rw [hb, get_zero]; exact cons_pos _ _
      · exact Nat.lt_trans (ih hb i) (snd_lt_cons a b)

theorem get_first (n : Nat) : get n 0 = head n := by
  induction n using listInduction <;> simp

theorem get_succ (n i : Nat) : get n (i+1) = get (tail n) i := by
  induction n using listInduction <;> simp

theorem drop_one (n : Nat) : drop n 1 = tail n := by
  induction n using listInduction <;> simp [drop]

theorem drop_add (n i j : Nat) : drop n (i+j) = drop (drop n i) j := by
  simp [drop]

theorem drop_succ (n i : Nat) : drop n (i+1) = tail (drop n i) := by
  rw [drop_add, drop_one]

theorem head_drop (n i : Nat) : head (drop n i) = get n i := by
  rw [← get_first, get_drop, Nat.add_zero]

theorem drop_eq_zero (n i : Nat) : drop n i = 0 ↔ length n ≤ i := by
  rw [← length_eq_zero, length_drop, Nat.sub_eq_zero_iff_le]

theorem drop_le (n i : Nat) : drop n i ≤ n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [drop_succ]
    by_cases h : drop n i = 0
    · simp [h]
    · exact Nat.le_trans (Nat.le_of_lt (tail_lt h)) ih

/-- The length is essential here since reads use zero as their default. -/
theorem ext {m n : Nat} (hl : length m = length n)
    (hx : ∀ i, i < length m → get m i = get n i) : m = n := by
  apply unpack_inj.mp
  apply List.ext_getElem?
  intro i
  by_cases h : i < length m
  · have h' : i < length n := hl ▸ h
    have e := hx i h
    simp only [get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem h', Option.getD_some] at e
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', e]
  · have h' : length n ≤ i := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h), List.getElem?_eq_none h']

@[simp] theorem set_get (n i : Nat) : set n i (get n i) = n := by
  apply ext (length_set ..)
  intro j hj
  by_cases h : i = j
  · subst j
    rw [length_set] at hj
    exact get_set_eq _ hj
  · exact get_set_ne _ _ h

/-- The decoder can also be implemented by a bounded division loop. -/
def splitFuel : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | r+1, n =>
    if n = 0 then (0,0)
    else if n % 2 = 0 then
      let p := splitFuel r (n/2)
      (p.1 + 1, p.2)
    else (0,n/2)

theorem splitFuel_correct {n r : Nat} (h : n ≤ r) : splitFuel r n = uncons n := by
  induction r generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn, splitFuel, uncons_zero]
  | succ r ih =>
    rw [splitFuel, uncons]
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn, dite_eq_right hn, ih (show n/2 ≤ r by omega)]

end LTF.A.Code
