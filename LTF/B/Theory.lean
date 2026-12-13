import LTF.B.ZF

namespace LTF.B
open Fm

/-- ∃ x (A ∧ B) in the primitive alphabet. -/
def pack (x : Nat) (a b : Fm) : Fm := neg (all x (imp a (neg b)))

/-- Only names 0 and 1 are used for the moving number.
Alternation permits a constant supply of variable names at every depth. -/
def nm : Nat → Nat → Fm
  | 0, x => emptyAt x
  | n+1, x => pack (1-x) (nm n (1-x)) (succAt (1-x) x)

theorem nm_free (n x v : Nat) (h : v ≠ x) : (nm n x).free v = false := by
  cases n with
  | zero => exact emptyAt_free h
  | succ n =>
    by_cases w : v = 1-x
    · simp [nm, pack, free, w]
    · simp only [nm, pack, free, nm_free n _ _ w, succAt_free w h,
        Bool.or_self, Bool.and_false]
termination_by n

/-- A one-place formula in slot 0. Its other names may be bound. -/
structure Unary where
  body : Fm
  closed : ∀ v : Nat, v ≠ 0 → body.free v = false

def instanceAt (u : Unary) (n : Nat) := pack 0 (nm n 0) u.body

theorem instance_closed (u : Unary) (n v : Nat) :
    (instanceAt u n).free v = false := by
  by_cases h : v = 0
  · simp [instanceAt, pack, free, h]
  · simp only [instanceAt, pack, free, nm_free n 0 v h, u.closed v h,
      Bool.or_self, Bool.and_false]

/-- Marker for the theory. In ZF mode every use of the extra scheme fails. -/
inductive Theory where
  | zf
  | te (e : Unary)

/-- Parameters suffice for reconstructing the formula at each axiom line. -/
inductive Origin where
  | k (a b : Fm)
  | s (a b c : Fm)
  | contra (a b : Fm)
  | inst (x y : Nat) (a : Fm)
  | dist (x : Nat) (a b : Fm)
  | refl (x : Nat)
  | subst (x y : Nat) (a : Fm)
  | zf (z : ZAx)
  | scheme (m : Nat)
  deriving DecidableEq, Repr

def Origin.read (t : Theory) : Origin → Option Fm
  | .k a b => some (imp a (imp b a))
  | .s a b c => some (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  | .contra a b => some (imp (imp (neg b) (neg a)) (imp a b))
  | .inst x y a =>
      if a.safe x y then some (imp (all x a) (a.sub x y)) else none
  | .dist x a b =>
      if a.free x then none else some (imp (all x (imp a b)) (imp a (all x b)))
  | .refl x => some (eq x x)
  | .subst x y a =>
      if a.safe x y then some (imp (eq x y) (imp a (a.sub x y))) else none
  | .zf z => some z.form
  | .scheme m => match t with
    | .zf => none
    | .te e => some (instanceAt e m)

inductive Rule where
  | ax (o : Origin)
  | mp (i j : Nat) (a : Fm)
  | gen (i x : Nat) (a : Fm)
  deriving DecidableEq, Repr

structure Line where
  out : Fm
  rule : Rule
  deriving DecidableEq, Repr

abbrev Tape := List Line

/-- Distances count back from the line being justified. 0 = immediately preceding. -/
def refAt (p : Tape) (i : Nat) : Option Fm := p[i]?.map Line.out

def Line.ok (t : Theory) (p : Tape) (l : Line) : Bool :=
  match l.rule with
  | .ax o => decide (o.read t = some l.out)
  | .mp i j a => decide (refAt p i = some (imp a l.out) ∧ refAt p j = some a)
  | .gen i x a => decide (refAt p i = some a ∧ l.out = all x a)

def scan (t : Theory) : Tape → Bool
  | [] => true
  | l :: p => scan t p && l.ok t p

def check (t : Theory) (p : Tape) (a : Fm) : Bool :=
  scan t p && decide (refAt p 0 = some a)

theorem check_iff {t : Theory} {p : Tape} {a : Fm} :
    check t p a = true ↔ scan t p = true ∧ refAt p 0 = some a := by
  simp [check]

theorem ref_append {p : Tape} {i : Nat} {a : Fm} (h : refAt p i = some a)
    (q : Tape) : refAt (p ++ q) i = some a := by
  have hi : i < p.length := by
    apply Nat.lt_of_not_ge; intro hi
    simp [refAt, List.getElem?_eq_none hi] at h
  unfold refAt; rw [List.getElem?_append_left hi]; exact h

theorem Line.ok_append {t : Theory} {p : Tape} {l : Line}
    (h : l.ok t p = true) (q : Tape) : l.ok t (p ++ q) = true := by
  rcases l with ⟨a, o⟩
  cases o <;> simp only [Line.ok, decide_eq_true_eq] at h ⊢
  · exact h
  · exact ⟨ref_append h.1 q, ref_append h.2 q⟩
  · exact ⟨ref_append h.1 q, h.2⟩

theorem scan_append {t : Theory} {p q : Tape} (h : scan t p = true)
    (g : scan t q = true) : scan t (p ++ q) = true := by
  induction p with
  | nil => exact g
  | cons l p ih =>
    rw [scan, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨ih h.1, Line.ok_append h.2 q⟩

theorem check_append {t : Theory} {p q : Tape} {a : Fm} (h : check t p a = true)
    (g : scan t q = true) : check t (p ++ q) a = true :=
  check_iff.mpr ⟨scan_append (check_iff.mp h).1 g, ref_append (check_iff.mp h).2 _⟩

theorem lift_origin {o : Origin} {a : Fm} (e : Unary)
    (h : o.read .zf = some a) : o.read (.te e) = some a := by
  cases o <;> first | exact h | contradiction

theorem lift_scan {p : Tape} (e : Unary) (h : scan .zf p = true) :
    scan (.te e) p = true := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    rw [scan, Bool.and_eq_true] at h ⊢
    refine ⟨ih h.1, ?_⟩
    have g := h.2
    rcases l with ⟨a,o⟩
    cases o <;> simp only [Line.ok, decide_eq_true_eq] at g ⊢
    · exact lift_origin e g
    · exact g
    · exact g

theorem lift_check {p : Tape} {a : Fm} (e : Unary) (h : check .zf p a = true) :
    check (.te e) p a = true :=
  check_iff.mpr ⟨lift_scan e (check_iff.mp h).1, (check_iff.mp h).2⟩

def single (o : Origin) (a : Fm) : Tape := [⟨a,.ax o⟩]

theorem single_correct {o : Origin} {a : Fm} {t : Theory}
    (h : o.read t = some a) : check t (single o a) a = true :=
  check_iff.mpr ⟨by simp [single, scan, Line.ok, h], rfl⟩

theorem scheme_two (e : Unary) (k : Nat) :
    check (.te e) (single (.scheme (k+2)) (instanceAt e (k+2)))
      (pack 0 (pack 1 (pack 0 (nm k 0) (succAt 0 1)) (succAt 1 0)) e.body) = true :=
  single_correct (o := .scheme (k+2)) rfl

def applyMP (p q : Tape) (a b : Fm) : Tape :=
  ⟨b, .mp q.length 0 a⟩ :: (q ++ p)

theorem applyMP_correct {t : Theory} {p q : Tape} {a b : Fm}
    (hp : check t p (imp a b) = true) (hq : check t q a = true) :
    check t (applyMP p q a b) b = true := by
  obtain ⟨sp,rp⟩ := check_iff.mp hp
  obtain ⟨sq,rq⟩ := check_iff.mp hq
  refine check_iff.mpr ⟨?_, rfl⟩
  rw [applyMP, scan, Bool.and_eq_true]
  refine ⟨scan_append sq sp, ?_⟩
  simp only [Line.ok, decide_eq_true_eq]
  refine ⟨?_, ref_append rq _⟩
  unfold refAt
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact rp

def applyGen (p : Tape) (x : Nat) (a : Fm) : Tape :=
  ⟨all x a, .gen 0 x a⟩ :: p

theorem applyGen_correct {t : Theory} {p : Tape} {a : Fm} (x : Nat)
    (hp : check t p a = true) : check t (applyGen p x a) (all x a) = true := by
  obtain ⟨sp,rp⟩ := check_iff.mp hp
  exact check_iff.mpr ⟨by simp [applyGen, scan, Line.ok, sp, rp], rfl⟩

end LTF.B
