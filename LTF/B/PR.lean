import LTF.B.Code

/-!
Primitive recursive numerical programs. The closure rules have no dependence on
the proof checker. In particular there is no closure rule for list recursion.
We implement the two list operations below by iterating a numerical transition
at most as many times as the *input code*, using strict decrease of its tail.
-/
namespace LTF.B

def iterN (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => f (iterN f b n)

theorem iterN_step (f : Nat → Nat) (b n : Nat) :
    iterN f b (n+1) = iterN f (f b) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem iterN_fixed {f : Nat → Nat} {b : Nat} (h : f b = b) (n : Nat) :
    iterN f b n = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterN, ih, h]

/-- A unary basis with primitive recursive arithmetic, projections of the
power-of-two pairing and iteration with variable initial value and count.
The iteration body may maintain the input and counter as part of its state. -/
inductive PR : (Nat → Nat) → Prop where
  | id : PR (fun x => x)
  | const (c : Nat) : PR (fun _ => c)
  | succ {f : Nat → Nat} (h : PR f) : PR (fun x => f x + 1)
  | comp {f g : Nat → Nat} (h : PR f) (j : PR g) : PR (fun x => f (g x))
  | pair {f g : Nat → Nat} (h : PR f) (j : PR g) : PR (fun x => cons (f x) (g x))
  | fst : PR hd
  | snd : PR tl
  | add {f g : Nat → Nat} (h : PR f) (j : PR g) : PR (fun x => f x + g x)
  | mul {f g : Nat → Nat} (h : PR f) (j : PR g) : PR (fun x => f x * g x)
  | sub {f g : Nat → Nat} (h : PR f) (j : PR g) : PR (fun x => f x - g x)
  | ifz {f g i : Nat → Nat} (h : PR f) (j : PR g) (k : PR i) :
      PR (fun x => if f x = 0 then g x else i x)
  | iter {f : Nat → Nat} (h : PR f) (b : Nat) : PR (fun n => iterN f b n)
  | iterFrom {f b n : Nat → Nat} (h : PR f) (hb : PR b) (hn : PR n) :
      PR (fun x => iterN f (b x) (n x))

theorem PR.congr {f g : Nat → Nat} (hf : PR f) (h : ∀ x, f x = g x) : PR g :=
  funext h ▸ hf

namespace PRList

/-- State holds the remaining list and the number of items already counted. -/
def count (s : Nat) : Nat :=
  if hd s = 0 then s else cons (tl (hd s)) (tl s + 1)

/-- State holds two lists. Each step pops the first and pushes onto the second. -/
def move (s : Nat) : Nat :=
  if hd s = 0 then s else cons (tl (hd s)) (cons (hd (hd s)) (tl s))

theorem count_pr : PR count :=
  PR.fst.ifz PR.id ((PR.snd.comp PR.fst).pair PR.snd.succ)

theorem move_pr : PR move :=
  PR.fst.ifz PR.id ((PR.snd.comp PR.fst).pair ((PR.fst.comp PR.fst).pair PR.snd))

universe u
variable {α : Type u}

theorem count_all (f : α → Nat) (p : List α) (a n : Nat)
    (h : encList f p ≤ n) :
    iterN count (cons (encList f p) a) n = cons 0 (p.length + a) := by
  induction p generalizing n a with
  | nil =>
    simp only [encList, List.length_nil, Nat.zero_add]
    exact iterN_fixed (by simp [count]) n
  | cons x p ih =>
    rw [encList] at h ⊢
    have ht := Nat.lt_of_lt_of_le (right_lt_cons _ _) h
    cases n with
    | zero => omega
    | succ n =>
      rw [iterN_step]
      simp only [count, hd_cons, tl_cons, cons_ne_zero, ite_false, List.length_cons]
      rw [ih (a+1) n (by omega)]
      congr 1
      omega

theorem move_all (f : α → Nat) (p q : List α) (n : Nat)
    (h : encList f p ≤ n) :
    iterN move (cons (encList f p) (encList f q)) n =
      cons 0 (encList f (p.reverse ++ q)) := by
  induction p generalizing n q with
  | nil =>
    simp only [encList, List.reverse_nil, List.nil_append]
    exact iterN_fixed (by simp [move]) n
  | cons x p ih =>
    rw [encList] at h ⊢
    have ht := Nat.lt_of_lt_of_le (right_lt_cons _ _) h
    cases n with
    | zero => omega
    | succ n =>
      rw [iterN_step]
      simp only [move, hd_cons, tl_cons, cons_ne_zero, ite_false,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (x::q) n (by omega)

def drain (p q : Nat) : Nat := tl (iterN move (cons p q) p)

theorem drain_encList (f : α → Nat) (p q : List α) :
    drain (encList f p) (encList f q) = encList f (p.reverse ++ q) := by
  rw [drain, move_all f p q _ (Nat.le_refl _), tl_cons]

theorem drain_pr {f g : Nat → Nat} (h : PR f) (j : PR g) :
    PR (fun x => drain (f x) (g x)) :=
  PR.snd.comp (move_pr.iterFrom (h.pair j) h)

end PRList

open PRList

def lenCode (x : Nat) : Nat := tl (iterN count (cons x 0) x)

def appCode (x y : Nat) : Nat := drain (drain x 0) y

theorem PR.length : PR lenCode :=
  PR.snd.comp (count_pr.iterFrom (PR.id.pair (.const 0)) PR.id)

theorem PR.append {f g : Nat → Nat} (h : PR f) (j : PR g) :
    PR (fun x => appCode (f x) (g x)) :=
  drain_pr (drain_pr h (.const 0)) j

universe u
variable {α : Type u}

@[simp] theorem lenCode_encList (f : α → Nat) (p : List α) :
    lenCode (encList f p) = p.length := by
  rw [lenCode, count_all f p 0 _ (Nat.le_refl _), tl_cons, Nat.add_zero]

@[simp] theorem appCode_encList (f : α → Nat) (p q : List α) :
    appCode (encList f p) (encList f q) = encList f (p ++ q) := by
  change drain (drain (encList f p) (encList f [])) (encList f q) = _
  rw [drain_encList, List.append_nil, drain_encList, List.reverse_reverse]

end LTF.B
