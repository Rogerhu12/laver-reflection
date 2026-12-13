import Std

/-!
Natural number wire format. Zero is reserved for the empty list.
The functions here are total, including on zero and malformed inputs.
-/
namespace LTF.B

def cons (a b : Nat) : Nat := 2^a * (2*b + 1)

theorem cons_pos (a b : Nat) : 0 < cons a b :=
  Nat.mul_pos (Nat.two_pow_pos a) (Nat.succ_pos _)

@[simp] theorem cons_ne_zero (a b : Nat) : cons a b ≠ 0 :=
  Nat.ne_of_gt (cons_pos a b)

theorem left_lt_cons (a b : Nat) : a < cons a b :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (Nat.succ_pos (2*b)))

theorem right_lt_cons (a b : Nat) : b < cons a b :=
  Nat.lt_of_lt_of_le (show b < 2*b + 1 by omega)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))

theorem cons_succ (a b : Nat) : cons (a+1) b = 2 * cons a b := by
  simp only [cons, Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]

/-- Split off the power of two, then remove the final odd bit. -/
def cut (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0)
  else if n % 2 = 0 then
    let p := cut (n / 2)
    (p.1 + 1, p.2)
  else (0, n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def hd (n : Nat) : Nat := (cut n).1
def tl (n : Nat) : Nat := (cut n).2

@[simp] theorem cut_zero : cut 0 = (0, 0) := by rw [cut]; simp
@[simp] theorem hd_zero : hd 0 = 0 := by simp [hd]
@[simp] theorem tl_zero : tl 0 = 0 := by simp [tl]

@[simp] theorem cut_cons (a b : Nat) : cut (cons a b) = (a, b) := by
  induction a with
  | zero =>
    rw [cut, dite_eq_right (cons_ne_zero 0 b)]
    have h : cons 0 b = 2*b + 1 := by simp [cons]
    rw [h, ite_eq_right (by omega)]
    exact Prod.ext rfl (show (2*b + 1)/2 = b by omega)
  | succ a ih =>
    rw [cut, dite_eq_right (cons_ne_zero (a+1) b), cons_succ, ite_eq_left (by omega)]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]

@[simp] theorem hd_cons (a b : Nat) : hd (cons a b) = a := by simp [hd]
@[simp] theorem tl_cons (a b : Nat) : tl (cons a b) = b := by simp [tl]

theorem cons_hd_tl {n : Nat} (hn : n ≠ 0) : cons (hd n) (tl n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold hd tl
    rw [cut, dite_eq_right hn]
    split
    · have hl : n/2 < n := by omega
      have h0 : n/2 ≠ 0 := by omega
      change cons ((cut (n/2)).1 + 1) (cut (n/2)).2 = n
      rw [cons_succ]
      change 2 * cons (hd (n/2)) (tl (n/2)) = n
      rw [ih _ hl h0]
      omega
    · change cons 0 (n/2) = n
      simp only [cons, Nat.pow_zero, Nat.one_mul]
      omega

theorem hd_lt {n : Nat} (hn : n ≠ 0) : hd n < n :=
  by have h := left_lt_cons (hd n) (tl n); rw [cons_hd_tl hn] at h; exact h

theorem tl_lt {n : Nat} (hn : n ≠ 0) : tl n < n :=
  by have h := right_lt_cons (hd n) (tl n); rw [cons_hd_tl hn] at h; exact h

@[simp] theorem cons_inj {a b c d : Nat} :
    cons a b = cons c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg hd h, by simpa using congrArg tl h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

universe u
variable {α : Type u}

def encList (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => cons (f x) (encList f xs)

def decList (g : Nat → Option α) (n : Nat) : Option (List α) :=
  if _h : n = 0 then some []
  else do
    let x ← g (hd n)
    let xs ← decList g (tl n)
    return x :: xs
termination_by n
decreasing_by exact tl_lt _h

@[simp] theorem decList_zero (g : Nat → Option α) : decList g 0 = some [] := by
  rw [decList]; simp

theorem decList_cons (g : Nat → Option α) (a b : Nat) :
    decList g (cons a b) = (do
      let x ← g a
      let xs ← decList g b
      return x :: xs) := by
  rw [decList, dite_eq_right (cons_ne_zero a b), hd_cons, tl_cons]

theorem decList_encList {f : α → Nat} {g : Nat → Option α}
    (h : ∀ x, g (f x) = some x) (xs : List α) :
    decList g (encList f xs) = some xs := by
  induction xs with
  | nil => exact decList_zero _
  | cons x xs ih =>
    rw [encList, decList_cons, h, ih]
    rfl

def node (tag : Nat) (xs : List Nat) : Nat := cons tag (encList id xs)

def unNode (n : Nat) : Option (Nat × List Nat) :=
  if n = 0 then none
  else (decList some (tl n)).map (fun xs => (hd n, xs))

@[simp] theorem unNode_zero : unNode 0 = none := by simp [unNode]

@[simp] theorem unNode_node (tag : Nat) (xs : List Nat) :
    unNode (node tag xs) = some (tag, xs) := by
  simp only [unNode, node, ite_eq_right (cons_ne_zero _ _), tl_cons, hd_cons]
  rw [decList_encList (f := id) (g := some) (fun _ => rfl) xs]
  rfl

theorem mem_lt_encList {x : α} {xs : List α} (f : α → Nat) (h : x ∈ xs) :
    f x < encList f xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [encList]
    rcases List.mem_cons.mp h with rfl | h
    · exact left_lt_cons _ _
    · exact Nat.lt_trans (ih h) (right_lt_cons _ _)

theorem child_lt_node {x : Nat} {xs : List Nat} (tag : Nat) (h : x ∈ xs) :
    x < node tag xs := Nat.lt_trans (mem_lt_encList id h) (right_lt_cons _ _)

/-- A partial element decoder which rejects aliases lifts to lists. -/
theorem encList_of_decList {f : α → Nat} {g : Nat → Option α}
    (h : ∀ {m x}, g m = some x → f x = m)
    {n : Nat} {xs : List α} (e : decList g n = some xs) : encList f xs = n := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [decList] at e
    split at e
    · rename_i h0
      cases Option.some.inj e
      exact h0.symm
    · rename_i h0
      obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨as, has, he⟩ := Option.bind_eq_some_iff.mp he
      cases Option.some.inj he
      rw [encList, h ha, ih _ (tl_lt h0) has, cons_hd_tl h0]

theorem node_of_unNode {n tag : Nat} {xs : List Nat}
    (h : unNode n = some (tag, xs)) : node tag xs = n := by
  rw [unNode] at h
  split at h
  · contradiction
  · rename_i hn
    obtain ⟨ys, hy, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rw [node, encList_of_decList (f := id) (g := some)
      (fun h => (Option.some.inj h).symm) hy, cons_hd_tl hn]

theorem unNode_eq_some_iff {n tag : Nat} {xs : List Nat} :
    unNode n = some (tag, xs) ↔ n = node tag xs :=
  ⟨fun h => (node_of_unNode h).symm, by rintro rfl; exact unNode_node _ _⟩

theorem node_inj {a b : Nat} {xs ys : List Nat} :
    node a xs = node b ys ↔ a = b ∧ xs = ys := by
  constructor
  · intro h
    simpa only [unNode_node, Option.some.injEq, Prod.mk.injEq] using congrArg unNode h
  · rintro ⟨rfl,rfl⟩
    rfl

end LTF.B
