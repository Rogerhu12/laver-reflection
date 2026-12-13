import LT.LTForm
import LT.Substitution
import LTF.B.Program
import LTF.B.Sound

namespace LTF.B
open Laver.Arith

/-! Arithmetic in the language of membership.

A formula in m slots has no free variables numbered m or higher. Every
quantifier constructed below binds slot m in an (m+1)-slot body. We use
the indices 0,...,n-1 for the initial environment of arithmetic variables.
Entering an arithmetic binder extends that environment at de Bruijn index
zero without changing any of the old set variable names.
-/
namespace ArithGraph

structure Scoped (m : Nat) where
  body : Fm
  bounded : ∀ v, m ≤ v → body.free v = false

variable {m n : Nat}

def eq (x y : Fin m) : Scoped m :=
  ⟨.eq x y, fun v h => by
    have hx : v ≠ x.val := by omega
    have hy : v ≠ y.val := by omega
    simp [Fm.free, hx, hy]⟩

def mem (x y : Fin m) : Scoped m :=
  ⟨.mem x y, fun v h => by
    have hx : v ≠ x.val := by omega
    have hy : v ≠ y.val := by omega
    simp [Fm.free, hx, hy]⟩

def neg (p : Scoped m) : Scoped m := ⟨.neg p.body, p.bounded⟩

def arr (p q : Scoped m) : Scoped m :=
  ⟨.imp p.body q.body, fun v h => by simp [Fm.free, p.bounded v h, q.bounded v h]⟩

def conj (p q : Scoped m) := neg (arr p (neg q))
def disj (p q : Scoped m) := arr (neg p) q
def equivF (p q : Scoped m) := conj (arr p q) (arr q p)

def univ (p : Scoped (m+1)) : Scoped m :=
  ⟨.all m p.body, fun v h => by
    by_cases hv : v = m
    · simp [Fm.free, hv]
    · simp [Fm.free, p.bounded v (by omega)]⟩

def existsF (p : Scoped (m+1)) : Scoped m := neg (univ (neg p))

def numeral (k : Nat) (x : Fin m) : Scoped m :=
  ⟨nm k x, fun v h => nm_free _ _ _ (by omega)⟩

def successor (x y : Fin m) : Scoped m :=
  ⟨succAt x y, fun v h => succAt_free (by omega) (by omega)⟩

theorem nat0_closed {v : Nat} (h : v ≠ 0) : (X.natFm 0).free v = false := by
  simp [X.natFm, X.natAt, X.base, X.step, X.member, X.eval,
    emptyAt, succAt, ZFHelpers.iffF, ZFHelpers.andF, ZFHelpers.orF, Fm.free, h]
  <;> grind

/-- A literal replacement of slot zero could be captured by the inductive
set binder. Use the verified simultaneous substitution algorithm. -/
def natural (x : Fin m) : Scoped m :=
  ⟨(X.natFm 0).subCA 0 x.val, fun v h => by
    apply Bool.eq_false_iff.mpr
    intro hc
    rw [Fm.subCA, Fm.free_rename] at hc
    obtain ⟨i, hi, he⟩ := hc
    by_cases hi0 : i = 0
    · simp [Fm.setAt, hi0] at he
      omega
    · rw [nat0_closed hi0] at hi
      contradiction⟩

/-- u and its iterates preserve the name when the context grows. -/
abbrev u (x : Fin m) := x.castSucc
abbrev u₂ (x : Fin m) := u (u x)
abbrev u₃ (x : Fin m) := u (u₂ x)
abbrev u₄ (x : Fin m) := u (u₃ x)
abbrev fresh (m : Nat) := Fin.last m

/-- w = {x,y}. -/
def doubleton (w x y : Fin m) : Scoped m :=
  let d := fresh m
  univ (equivF (mem d (u w)) (disj (eq d (u x)) (eq d (u y))))

/-- w = {{x},{x,y}}. -/
def orderedPair (w x y : Fin m) : Scoped m :=
  let a := u (fresh m)
  let b := fresh (m+1)
  existsF (existsF (conj (doubleton a (u₂ x) (u₂ x))
    (conj (doubleton b (u₂ x) (u₂ y)) (doubleton (u₂ w) a b))))

/-- The graph f contains the ordered pair (i,a). -/
def entry (f i a : Fin m) : Scoped m :=
  let w := fresh m
  existsF (conj (mem w (u f)) (orderedPair w (u i) (u a)))

def atMost (i y : Fin m) := disj (mem i y) (eq i y)

/-- Every member is a genuine pair on the specified domain and range. -/
def pairsOnly (f y : Fin m) : Scoped m :=
  let w := fresh m
  let i := u (fresh (m+1))
  let a := fresh (m+2)
  univ (arr (mem w (u f))
    (existsF (existsF (conj (atMost i (u₃ y))
      (conj (natural a) (orderedPair (u₂ w) i a))))))

/-- Each i ≤ y has a unique value. -/
def totalSingle (f y : Fin m) : Scoped m :=
  let i := fresh m
  let a := fresh (m+1)
  let b := fresh (m+2)
  univ (arr (atMost i (u y)) (existsF (conj (entry (u₂ f) (u i) a)
    (univ (arr (entry (u₃ f) (u₂ i) b) (eq b (u a)))))))

abbrev Binary := {j : Nat} → Fin j → Fin j → Scoped j
abbrev Ternary := {j : Nat} → Fin j → Fin j → Fin j → Scoped j

def starts (base : Binary) (x f : Fin m) : Scoped m :=
  let i := u (fresh m)
  let a := fresh (m+1)
  existsF (existsF (conj (numeral 0 i)
    (conj (entry (u₂ f) i a) (base (u₂ x) a))))

def steps (next : Ternary) (x y f : Fin m) : Scoped m :=
  let i := fresh m
  let j := fresh (m+1)
  let a := fresh (m+2)
  let b := fresh (m+3)
  univ (arr (mem i (u y))
    (univ (arr (successor (u i) j)
      (univ (arr (entry (u₃ f) (u₂ i) a)
        (univ (arr (entry (u₄ f) (u₂ j) b) (next (u₄ x) (u a) b))))))))

/-- z is the last value of a finite recursion on the ordinal y+1. -/
def recursion (base : Binary) (next : Ternary) (x y z : Fin m) : Scoped m :=
  let f := fresh m
  conj (natural x) (conj (natural y) (existsF (
    conj (pairsOnly f (u y)) (conj (totalSingle f (u y))
      (conj (starts base (u x) f) (conj (steps next (u x) (u y) f)
        (entry f (u y) (u z))))))))

def addition : Ternary :=
  fun x y z => recursion eq (fun _ a b => successor a b) x y z

def multiplication : Ternary :=
  fun x y z => recursion (fun _ a => numeral 0 a) (fun w a b => addition a w b) x y z

def exponentiation : Ternary :=
  fun x y z => recursion (fun _ a => numeral 1 a)
    (fun w a b => multiplication a w b) x y z


/-- The two operand outputs occupy different fresh positions. -/
def combine (g : Ternary) (z : Fin m) (p q : Scoped (m+2)) : Scoped m :=
  existsF (existsF (conj p (conj q (g (u (fresh m)) (fresh (m+1)) (u₂ z)))))

def value {n : Nat} : Term n → {m : Nat} → (Fin n → Fin m) → Fin m → Scoped m
  | .var i, _, ρ, z => eq (ρ i) z
  | .num k, _, _, z => numeral k z
  | .add t s, m, ρ, z => combine addition z
      (value t (u₂ ∘ ρ) (u (fresh m))) (value s (u₂ ∘ ρ) (fresh (m+1)))
  | .mul t s, m, ρ, z => combine multiplication z
      (value t (u₂ ∘ ρ) (u (fresh m))) (value s (u₂ ∘ ρ) (fresh (m+1)))
  | .pow t s, m, ρ, z => combine exponentiation z
      (value t (u₂ ∘ ρ) (u (fresh m))) (value s (u₂ ∘ ρ) (fresh (m+1)))

def atom (rel : Binary) (ρ : Fin n → Fin m) (t s : Term n) : Scoped m :=
  let a := u (fresh m)
  let b := fresh (m+1)
  existsF (existsF (conj (value t (u₂ ∘ ρ) a)
    (conj (value s (u₂ ∘ ρ) b) (rel a b))))

def extend (ρ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases (fresh m) (u ∘ ρ)

@[simp] theorem extend_zero (ρ : Fin n → Fin m) : (extend ρ 0).val = m := rfl

@[simp] theorem extend_old (ρ : Fin n → Fin m) (i : Fin n) :
    (extend ρ i.succ).val = (ρ i).val := by simp [extend, u]

def formula {n : Nat} : Form n → {m : Nat} → (Fin n → Fin m) → Scoped m
  | .eq t s, _, ρ => atom eq ρ t s
  | .lt t s, _, ρ => atom mem ρ t s
  | .neg p, _, ρ => neg (formula p ρ)
  | .imp p q, _, ρ => arr (formula p ρ) (formula q ρ)
  | .all p, m, ρ => univ (arr (natural (fresh m)) (formula p (extend ρ)))

end ArithGraph

def translate {n : Nat} (a : Form n) : Fm := (ArithGraph.formula a id).body

theorem translate_free {n : Nat} (a : Form n) (v : Nat) (h : n ≤ v) :
    (translate a).free v = false := (ArithGraph.formula a id).bounded v h

def unaryHat (a : Form 1) : Unary := ⟨translate a, fun v h => translate_free a v (by omega)⟩

def sigmaHat : Unary := unaryHat Laver.Arith.sigma

/-- Shared graph convention for instantiating an arithmetic formula with one
parameter. The numeral is evaluated once, outside the whole matrix. -/
def translatePlug (a : Form 1) (k : Nat) : Fm := pack 0 (nm k 0) (translate a)

theorem translatePlug_eq (a : Form 1) (k : Nat) :
    translatePlug a k = instanceAt (unaryHat a) k := rfl

theorem translatePlug_sigma (k : Nat) :
    translatePlug Laver.Arith.sigma k = instanceAt sigmaHat k := rfl

theorem translatePlug_closed (a : Form 1) (k v : Nat) :
    (translatePlug a k).free v = false :=
  instance_closed (unaryHat a) k v

theorem holds_translatePlug {α : Type _} {r : α → α → Prop} {s : Nat → α}
    {T : Theory} (M : Satisfies r T) (a : Form 1) {k : Nat} {d : α}
    (hd : IsNum r k d) :
    Fm.Holds r s (translatePlug a k) ↔ Fm.Holds r (Fm.setAt s 0 d) (translate a) :=
  instanceAt_value M (unaryHat a) hd

/-! The following semantics does not assume arithmetic operations are
standard. It interprets the finite recursion clauses in a general membership
structure, proves the compiler agrees with these clauses at all arities,
and compares literal arithmetic substitution with shared graph evaluation. -/

namespace ArithGraph

open Fm
universe u'
variable {α : Type u'} {r : α → α → Prop} {s : Nat → α} {m n : Nat}

/-- Here the natural-number domain may be nonstandard. -/
def InOmega (R : α → α → Prop) (a : α) := Holds R (fun _ => a) (X.natFm 0)

theorem holds_natural (x : Fin m) :
    Holds r s (natural x).body ↔ InOmega r (s x) := by
  unfold natural InOmega
  apply (holds_subCA ..).trans
  apply holds_congr
  intro i hi
  by_cases h : i = 0
  · simp [setAt, h]
  · rw [nat0_closed h] at hi
    contradiction

theorem holds_eq (x y : Fin m) : Holds r s (eq x y).body ↔ s x = s y := Iff.rfl
theorem holds_mem (x y : Fin m) : Holds r s (mem x y).body ↔ r (s x) (s y) := Iff.rfl

theorem holds_conj (p q : Scoped m) :
    Holds r s (conj p q).body ↔ Holds r s p.body ∧ Holds r s q.body :=
  holds_andF ..

theorem holds_disj (p q : Scoped m) :
    Holds r s (disj p q).body ↔ Holds r s p.body ∨ Holds r s q.body :=
  holds_orF ..

theorem holds_equiv (p q : Scoped m) :
    Holds r s (equivF p q).body ↔ (Holds r s p.body ↔ Holds r s q.body) :=
  holds_iffF ..

theorem holds_arr (p q : Scoped m) :
    Holds r s (arr p q).body ↔ (Holds r s p.body → Holds r s q.body) := Iff.rfl

theorem holds_ex (p : Scoped (m+1)) :
    Holds r s (existsF p).body ↔ ∃ d, Holds r (setAt s m d) p.body :=
  holds_exF ..

theorem holds_univ (p : Scoped (m+1)) :
    Holds r s (univ p).body ↔ ∀ d, Holds r (setAt s m d) p.body := Iff.rfl

theorem holds_numeral (k : Nat) (x : Fin m) :
    Holds r s (numeral k x).body ↔ IsNum r k (s x) := holds_nm ..

theorem holds_successor (x y : Fin m) :
    Holds r s (successor x y).body ↔ IsSucc r (s x) (s y) := holds_succAt ..

theorem read_old (σ : Nat → α) (a : α) (i : Fin m) :
    setAt σ m a (u i) = σ i := by
  change (if i.val = m then a else σ i) = _
  rw [ite_eq_right (Nat.ne_of_lt i.isLt)]

theorem read_new (σ : Nat → α) (a : α) (j : Nat) :
    setAt σ j a (fresh j) = a := by simp [setAt, fresh]

def Doubleton (R : α → α → Prop) (w x y : α) :=
  ∀ d, R d w ↔ d = x ∨ d = y

def Pair (R : α → α → Prop) (w x y : α) :=
  ∃ a b, Doubleton R a x x ∧ Doubleton R b x y ∧ Doubleton R w a b

def Entry (R : α → α → Prop) (f i a : α) := ∃ w, R w f ∧ Pair R w i a

def AtMost (R : α → α → Prop) (i y : α) := R i y ∨ i = y

def FiniteFunction (R : α → α → Prop) (f y : α) :=
  (∀ w, R w f → ∃ i a, AtMost R i y ∧ InOmega R a ∧ Pair R w i a) ∧
  (∀ i, AtMost R i y → ∃ a, Entry R f i a ∧ ∀ b, Entry R f i b → b = a)

def RecGraph (R : α → α → Prop) (B : α → α → Prop) (D : α → α → α → Prop)
    (x y z : α) :=
  InOmega R x ∧ InOmega R y ∧ ∃ f, FiniteFunction R f y ∧
  (∃ i a, IsNum R 0 i ∧ Entry R f i a ∧ B x a) ∧
  (∀ i, R i y → ∀ j, IsSucc R i j → ∀ a, Entry R f i a → ∀ b, Entry R f j b → D x a b) ∧
  Entry R f y z

theorem holds_doubleton (w x y : Fin m) :
    Holds r s (doubleton w x y).body ↔ Doubleton r (s w) (s x) (s y) := by
  simp only [doubleton, holds_univ, holds_equiv, holds_mem, holds_disj, holds_eq,
    read_new, read_old, Doubleton]

theorem holds_pair (w x y : Fin m) :
    Holds r s (orderedPair w x y).body ↔ Pair r (s w) (s x) (s y) := by
  simp only [orderedPair, holds_ex, holds_conj, holds_doubleton, Pair, u₂, read_new, read_old]

theorem holds_entry (f i a : Fin m) :
    Holds r s (entry f i a).body ↔ Entry r (s f) (s i) (s a) := by
  simp only [entry, holds_ex, holds_conj, holds_mem, holds_pair, Entry, read_new, read_old]

theorem holds_atMost (i y : Fin m) :
    Holds r s (atMost i y).body ↔ AtMost r (s i) (s y) := by
  simp only [atMost, holds_disj, holds_mem, holds_eq, AtMost]

theorem holds_recursion (base : Binary) (next : Ternary)
    (B : α → α → Prop) (D : α → α → α → Prop)
    (hb : ∀ {j} (s : Nat → α) (x a : Fin j), Holds r s (base x a).body ↔ B (s x) (s a))
    (hn : ∀ {j} (s : Nat → α) (x a b : Fin j),
      Holds r s (next x a b).body ↔ D (s x) (s a) (s b))
    (x y z : Fin m) :
    Holds r s (recursion base next x y z).body ↔ RecGraph r B D (s x) (s y) (s z) := by
  simp only [recursion, starts, steps, pairsOnly, totalSingle, holds_conj, holds_univ,
    holds_ex, holds_arr, holds_entry, holds_atMost, holds_natural, holds_numeral,
    holds_successor, holds_pair, holds_mem, holds_eq, hb, hn, u₄, u₃, u₂,
    read_new, read_old, RecGraph, FiniteFunction, and_assoc]


open Laver.Arith
def AddGraph (R : α → α → Prop) := RecGraph R Eq (fun _ => IsSucc R)
def MulGraph (R : α → α → Prop) :=
  RecGraph R (fun _ => IsNum R 0) (fun w a b => AddGraph R a w b)
def PowGraph (R : α → α → Prop) :=
  RecGraph R (fun _ => IsNum R 1) (fun w a b => MulGraph R a w b)

theorem holds_addition (x y z : Fin m) :
    Holds r s (addition x y z).body ↔ AddGraph r (s x) (s y) (s z) :=
  holds_recursion eq (fun _ => successor) Eq (fun _ => IsSucc r)
    (fun _ => holds_eq) (fun _ _ => holds_successor) x y z

theorem holds_multiplication (x y z : Fin m) :
    Holds r s (multiplication x y z).body ↔ MulGraph r (s x) (s y) (s z) :=
  holds_recursion (fun _ => numeral 0) (fun w a b => addition a w b)
    (fun _ => IsNum r 0) (fun w a b => AddGraph r a w b)
    (fun _ _ => holds_numeral 0) (fun _ w a b => holds_addition a w b) x y z

theorem holds_exponentiation (x y z : Fin m) :
    Holds r s (exponentiation x y z).body ↔ PowGraph r (s x) (s y) (s z) :=
  holds_recursion (fun _ => numeral 1) (fun w a b => multiplication a w b)
    (fun _ => IsNum r 1) (fun w a b => MulGraph r a w b)
    (fun _ _ => holds_numeral 1) (fun _ w a b => holds_multiplication a w b) x y z

def TV (R : α → α → Prop) (σ : Fin n → α) : Term n → α → Prop
  | .var i, z => σ i = z
  | .num k, z => IsNum R k z
  | .add t u, z => ∃ a b, TV R σ t a ∧ TV R σ u b ∧ AddGraph R a b z
  | .mul t u, z => ∃ a b, TV R σ t a ∧ TV R σ u b ∧ MulGraph R a b z
  | .pow t u, z => ∃ a b, TV R σ t a ∧ TV R σ u b ∧ PowGraph R a b z

def extendVal (d : α) (σ : Fin n → α) : Fin (n+1) → α := Fin.cases d σ

def Sat (R : α → α → Prop) {n : Nat} (σ : Fin n → α) : Form n → Prop
  | .eq t u => ∃ a b, TV R σ t a ∧ TV R σ u b ∧ a = b
  | .lt t u => ∃ a b, TV R σ t a ∧ TV R σ u b ∧ R a b
  | .neg p => ¬ Sat R σ p
  | .imp p q => Sat R σ p → Sat R σ q
  | .all p => ∀ d, InOmega R d → Sat R (extendVal d σ) p

def env (s : Nat → α) (ρ : Fin n → Fin m) : Fin n → α := fun i => s (ρ i)

theorem env_two (s : Nat → α) (ρ : Fin n → Fin m) (a b : α) :
    env (setAt (setAt s m a) (m+1) b) (u₂ ∘ ρ) = env s ρ := by
  funext i
  simp only [env, Function.comp_apply, u₂, read_old]

theorem env_extend (s : Nat → α) (ρ : Fin n → Fin m) (a : α) :
    env (setAt s m a) (extend ρ) = extendVal a (env s ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact read_new s a m
  · simp [env, extendVal, extend]
    exact read_old s a (ρ j)

theorem holds_value (t : Term n) (ρ : Fin n → Fin m) (z : Fin m) :
    Holds r s (value t ρ z).body ↔ TV r (env s ρ) t (s z) := by
  induction t generalizing m s with
  | var i => exact holds_eq ..
  | num k => exact holds_numeral ..
  | add t p ih jh | mul t p ih jh | pow t p ih jh =>
    simp only [value, combine, holds_ex, holds_conj, ih, jh, holds_addition,
      holds_multiplication, holds_exponentiation, env_two, u₂, read_new, read_old, TV]

theorem holds_formula (p : Form n) (ρ : Fin n → Fin m) :
    Holds r s (formula p ρ).body ↔ Sat r (env s ρ) p := by
  induction p generalizing m s with
  | eq t p | lt t p =>
    simp only [formula, atom, holds_ex, holds_conj, holds_value, holds_eq, holds_mem,
      env_two, read_new, read_old, Sat]
  | neg p ih => exact not_congr (ih ρ)
  | imp p q ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all p ih =>
    simp only [formula, holds_univ, holds_arr, holds_natural, ih, env_extend,
      read_new, Sat]


theorem tv_lift (σ : Fin n → α) (t : Term n) (d z : α) :
    TV r (extendVal d σ) t.lift z ↔ TV r σ t z := by
  induction t generalizing z with
  | var i => simp [TV, Term.lift, extendVal]
  | num k => rfl
  | add _ _ ih jh | mul _ _ ih jh | pow _ _ ih jh =>
    simp only [Term.lift, TV, ih, jh]

def Realizes (R : α → α → Prop) (δ : Sub n m) (σ : Fin n → α) (τ : Fin m → α) :=
  ∀ i z, TV R τ (δ i) z ↔ σ i = z

variable {δ : Sub n m} {σ : Fin n → α} {τ : Fin m → α}

theorem realizes_up (h : Realizes r δ σ τ) (d : α) :
    Realizes r δ.up (extendVal d σ) (extendVal d τ) := by
  intro i z
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Sub.up, Fin.cases_succ, tv_lift, h j z]
    simp [extendVal]

theorem tv_sub (h : Realizes r δ σ τ) (t : Term n) (z : α) :
    TV r τ (t.sub δ) z ↔ TV r σ t z := by
  induction t generalizing z with
  | var i => exact h i z
  | num k => rfl
  | add _ _ ih jh | mul _ _ ih jh | pow _ _ ih jh =>
    simp only [Term.sub, TV, ih, jh]

theorem sat_sub (h : Realizes r δ σ τ) (p : Form n) :
    Sat r τ (p.sub δ) ↔ Sat r σ p := by
  induction p generalizing m with
  | eq | lt => simp only [Form.sub, Sat, tv_sub h]
  | neg _ ih => exact not_congr (ih h)
  | imp _ _ ih jh => exact imp_congr (ih h) (jh h)
  | all _ ih =>
    simp only [Form.sub, Sat]
    exact forall_congr' fun d => imp_congr Iff.rfl (ih (realizes_up h d))

theorem translate_subst {T : Theory} (M : Satisfies r T) (a : Form 1) (k : Nat) :
    Holds r s (translate (a.inst (.num k))) ↔ Holds r s (translatePlug a k) := by
  letI : Nonempty α := ⟨s 0⟩
  obtain ⟨d, hd⟩ := isNum_exists M k
  rw [translatePlug_eq, instanceAt_value M _ hd]
  change Holds r s (formula (a.sub (Sub.plug (.num k))) id).body ↔
    Holds r (setAt s 0 d) (formula a id).body
  rw [holds_formula, holds_formula]
  apply sat_sub
  intro i z
  have hi : i = 0 := by omega
  subst i
  change IsNum r k z ↔ setAt s 0 d 0 = z
  simp only [setAt, ↓reduceIte]
  exact ⟨isNum_unique M hd, fun e => e ▸ hd⟩

end ArithGraph
end LTF.B
