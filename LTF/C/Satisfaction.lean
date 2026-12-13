import Std

/-!
Pure membership, with equality, and finite tuples of free variables.
All theorems in this file are about Lean structures.  In particular the
inductive type of formulas here indexes external (standard) finite trees.
-/
namespace LTF.C.Sat

inductive Form : Nat → Type
  | eq {n} (i j : Fin n) : Form n
  | mem {n} (i j : Fin n) : Form n
  | neg {n} (p : Form n) : Form n
  | and {n} (p q : Form n) : Form n
  | ex {n} (p : Form (n+1)) : Form n

variable {U : Type} {n m : Nat}

def push (x : U) (s : Fin n → U) : Fin (n+1) → U :=
  Fin.cases x s

@[simp] theorem push_zero (x : U) (s : Fin n → U) : push x s 0 = x := rfl
@[simp] theorem push_succ (x : U) (s : Fin n → U) (i : Fin n) :
    push x s i.succ = s i := by simp [push]

theorem push_range {D : U → Prop} {x : U} {s : Fin n → U}
    (hx : D x) (hs : ∀ i, D (s i)) : ∀ i, D (push x s i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ j => simpa using hs j

def eval (mem : U → U → Prop) (D : U → Prop) : {n : Nat} → Form n → (Fin n → U) → Prop
  | _, .eq i j, s => s i = s j
  | _, .mem i j, s => mem (s i) (s j)
  | _, .neg p, s => ¬ eval mem D p s
  | _, .and p q, s => eval mem D p s ∧ eval mem D q s
  | _, .ex p, s => ∃ x, D x ∧ eval mem D p (push x s)

structure Elem (mem : U → U → Prop) (D E : U → Prop) (f : U → U) : Prop where
  maps : ∀ ⦃x⦄, D x → E (f x)
  pres : ∀ {n} (p : Form n) (s : Fin n → U), (∀ i, D (s i)) →
    (eval mem D p s ↔ eval mem E p (f ∘ s))

variable {D E : U → Prop} {f : U → U} {x y : U}

theorem Elem.refl (mem : U → U → Prop) (D : U → Prop) : Elem mem D D id :=
  ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩

def two (x y : U) : Fin 2 → U := push x (push y Fin.elim0)
theorem two_range (hx : D x) (hy : D y) : ∀ i, D (two x y i) :=
  push_range hx (push_range hy (fun i => Fin.elim0 i))

theorem Elem.mem {R : U → U → Prop} (h : Elem R D E f) (hx : D x) (hy : D y) :
    R x y ↔ R (f x) (f y) := by
  simpa only [eval, two, push_zero, push_succ, Function.comp_apply] using h.pres (.mem 0 (Fin.succ 0)) (two x y) (two_range hx hy)

variable {mem : U → U → Prop}

theorem Elem.eq (h : Elem mem D E f) (hx : D x) (hy : D y) :
    x = y ↔ f x = f y := by
  simpa only [eval, two, push_zero, push_succ, Function.comp_apply] using h.pres (.eq 0 (Fin.succ 0)) (two x y) (two_range hx hy)

/-- Put a bound on every quantifier and rename parameters.  The bound is
shifted through each binder along with the original free variables. -/
def rel : {n m : Nat} → Form n → (Fin n → Fin m) → Fin m → Form m
  | _, _, .eq i j, r, _ => .eq (r i) (r j)
  | _, _, .mem i j, r, _ => .mem (r i) (r j)
  | _, _, .neg p, r, a => .neg (rel p r a)
  | _, _, .and p q, r, a => .and (rel p r a) (rel q r a)
  | _, _, .ex p, r, a =>
    .ex (.and (.mem 0 a.succ) (rel p (push 0 (Fin.succ ∘ r)) a.succ))

theorem eval_rel (p : Form n) (r : Fin n → Fin m) (a : Fin m) (s : Fin m → U)
    (sub : ∀ x, mem x (s a) → D x) :
    eval mem D (rel p r a) s ↔ eval mem (fun x => mem x (s a)) p (s ∘ r) := by
  induction p generalizing m with
  | eq | mem => rfl
  | neg _ ih => exact not_congr (ih r a s sub)
  | and _ _ ih jh => exact and_congr (ih r a s sub) (jh r a s sub)
  | ex p ih =>
    simp only [rel, eval, push_zero, push_succ]
    apply exists_congr
    intro x
    have he : push x s ∘ push (0 : Fin (m+1)) (Fin.succ ∘ r) = push x (s ∘ r) := by
      funext i
      cases i using Fin.cases <;> simp
    have hh := ih (push 0 (Fin.succ ∘ r)) a.succ (push x s) (by simpa)
    rw [he, push_succ] at hh
    exact ⟨fun h => ⟨h.2.1, hh.mp h.2.2⟩, fun h => ⟨sub x h.1, h.1, hh.mpr h.2⟩⟩

theorem restrict (h : Elem mem D E f) {a : U} (ha : D a)
    (sub : ∀ x, mem x a → D x) (sub' : ∀ x, mem x (f a) → E x) :
    Elem mem (fun x => mem x a) (fun x => mem x (f a)) f := by
  refine ⟨fun {x} hx => (h.mem (sub x hx) ha).mp hx, ?_⟩
  intro n p s hs
  have hh := h.pres (rel p Fin.succ 0) (push a s) (push_range ha (fun i => sub _ (hs i)))
  rw [eval_rel _ _ _ _ sub, eval_rel _ _ _ _ sub'] at hh
  simpa [Function.comp_def] using hh

def Form.iff (p q : Form n) : Form n :=
  .and (.neg (.and p (.neg q))) (.neg (.and q (.neg p)))

theorem eval_iff (p q : Form n) (s : Fin n → U) :
    eval mem D (p.iff q) s ↔ (eval mem D p s ↔ eval mem D q s) := by
  simp only [Form.iff, eval, not_and, Classical.not_not, iff_iff_implies_and_implies]

def Form.allIn (a : Fin m) (p : Form (m+1)) : Form m :=
  .neg (.ex (.and (.mem 0 a.succ) (.neg p)))

theorem eval_allIn (a : Fin m) (p : Form (m+1)) (s : Fin m → U)
    (sub : ∀ x, mem x (s a) → D x) :
    eval mem D (.allIn a p) s ↔ ∀ x, mem x (s a) → eval mem D p (push x s) := by
  simp only [Form.allIn, eval, push_zero, push_succ, not_exists, not_and, Classical.not_not]
  exact ⟨fun h x hx => h x (sub x hx) hx, fun h x _ => h x⟩

def old (i : Fin m) : (n : Nat) → Fin (m+n)
  | 0 => i
  | n+1 => (old i n).succ

def fresh (m : Nat) : (n : Nat) → Fin n → Fin (m+n)
  | 0 => Fin.elim0
  | n+1 => push 0 (Fin.succ ∘ fresh m n)

def join (s : Fin m → U) : {n : Nat} → (Fin n → U) → Fin (m+n) → U
  | 0, _ => s
  | _+1, t => push (t 0) (join s (t ∘ Fin.succ))

theorem join_old (s : Fin m → U) (t : Fin n → U) (i : Fin m) :
    join s t (old i n) = s i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [join, old, ih]

theorem join_fresh (s : Fin m → U) (t : Fin n → U) :
    join s t ∘ fresh m n = t := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa [join, fresh] using congrFun (ih (t ∘ Fin.succ)) j

/-- Quantify an entire tuple with one common bound. -/
def Form.allN (a : Fin m) : (n : Nat) → Form (m+n) → Form m
  | 0, p => p
  | n+1, p => .allN a n (.allIn (old a n) p)

theorem eval_allN (a : Fin m) (n : Nat) (p : Form (m+n)) (s : Fin m → U)
    (sub : ∀ x, mem x (s a) → D x) :
    eval mem D (.allN a n p) s ↔
      ∀ t : Fin n → U, (∀ i, mem (t i) (s a)) → eval mem D p (join s t) := by
  induction n with
  | zero => exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    rw [Form.allN, ih]
    constructor
    · intro h t ht
      have hh := h (t ∘ Fin.succ) (fun i => ht i.succ)
      rw [eval_allIn _ _ _ (by simpa [join_old] using sub), join_old] at hh
      exact hh (t 0) (ht 0)
    · intro h t ht
      rw [eval_allIn _ _ _ (by simpa [join_old] using sub), join_old]
      intro x hx
      have hh := h (push x t) (push_range (D := fun y => mem y (s a)) hx ht)
      simpa [join, Function.comp_def] using hh

def test (p : Form n) : Form 2 :=
  .allN 0 n ((rel p (fresh 2 n) (old 0 n)).iff (rel p (fresh 2 n) (old 1 n)))

theorem eval_test (p : Form n) (s : Fin 2 → U)
    (sa : ∀ x, mem x (s 0) → D x) (sb : ∀ x, mem x (s 1) → D x) :
    eval mem D (test p) s ↔
      ∀ t : Fin n → U, (∀ i, mem (t i) (s 0)) →
      (eval mem (fun x => mem x (s 0)) p t ↔ eval mem (fun x => mem x (s 1)) p t) := by
  rw [test, eval_allN _ _ _ _ sa]
  apply forall_congr'
  intro t
  rw [eval_iff, eval_rel _ _ _ _ (by simpa [join_old] using sa),
      eval_rel _ _ _ _ (by simpa [join_old] using sb), join_old, join_old, join_fresh]

theorem moveIncl (h : Elem mem D E f) {a b : U} (ha : D a) (hb : D b)
    (sa : ∀ x, mem x a → D x) (sb : ∀ x, mem x b → D x)
    (ta : ∀ x, mem x (f a) → E x) (tb : ∀ x, mem x (f b) → E x)
    (inc : Elem mem (fun x => mem x a) (fun x => mem x b) id) :
    Elem mem (fun x => mem x (f a)) (fun x => mem x (f b)) id := by
  constructor
  · have hh := h.pres (.allIn 0 (.mem 0 2)) (two a b) (two_range ha hb)
    rw [eval_allIn _ _ _ sa, eval_allIn _ _ _ ta] at hh
    exact fun {x} hx => hh.mp (fun _ hy => inc.maps hy) x hx
  · intro n p
    have hh := h.pres (test p) (two a b) (two_range ha hb)
    rw [eval_test _ _ sa sb, eval_test _ _ ta tb] at hh
    exact hh.mp (inc.pres p)

end LTF.C.Sat
