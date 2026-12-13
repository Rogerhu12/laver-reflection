import LTF.F.Numerals

/-! Course of values for internal codes. The arithmetic and weakening
rules are the argument types of the upstream order calculus. -/
namespace LTF.F.Internal
open Laver.Arith

structure OrderRules : Prop where
  wk : ∀ {n} {Γ : Context n} {p : Form n}, Proof Γ p → Proof (raiseCtx Γ) p.lift
  ltZ : ∀ {n} {Γ : Context n} (s : Term n), Proof Γ (.neg (.lt s (.num 0)))
  ltSplit : ∀ {n} {Γ : Context n} {s t : Term n} {r : Form n},
    Proof Γ (.lt s (Laver.Arith.next t)) →
    Proof (.lt s t :: Γ) r → Proof (.eq s t :: Γ) r → Proof Γ r

namespace Code
open Trace

variable {n : Nat} {Γ : Context n}

def ids : Sub n n := Term.var

theorem identity (p : Form n) : p.sub ids = p := by
  have idT {m : Nat} (t : Term m) : t.sub ids = t := by
    induction t <;> simp_all [Term.sub, ids]
  have up {m : Nat} : (ids (n := m)).up = ids := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  induction p <;> simp_all [Form.sub, up, idT]

def below (p : Form (n+1)) : Form (n+1) :=
  .all (.imp (.lt (.var 0) (.var 1)) (skip p))

theorem below_zero (p : Form (n+1)) :
    (below p).inst (.num 0) = .all (.imp (.lt (.var 0) (.num 0)) p) := by
  have e : (skip p).sub (Sub.plug (.num 0 : Term n)).up = p := by
    unfold skip
    rw [twice, composeUp]
    have c : compose (Sub.shift n) (Sub.plug (.num 0)) = ids := rfl
    rw [c]
    have j : (ids (n := n)).up = ids := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i <;> rfl
    rw [j, identity]
  change Form.all (.imp (.lt (.var 0) (.num 0))
    ((skip p).sub (Sub.plug (.num 0 : Term n)).up)) = _
  rw [e]

theorem below_succ (p : Form (n+1)) :
    (below p).sub (succSub n) =
      .all (.imp (.lt (.var 0) (Laver.Arith.next (.var 1))) (skip p)) := by
  have e : (skip p).sub (succSub n).up = skip p := by
    unfold skip
    rw [twice, composeUp] <;> rfl
  change Form.all (.imp (.lt (.var 0) (Laver.Arith.next (.var 1)))
    ((skip p).sub (succSub n).up)) = _
  rw [e]

theorem swap {Δ : Context (n+2)} (p : Form (n+1))
    (eq : Proof Δ (.eq (.var 0) (.var 1))) (h : Proof Δ p.lift) :
    Proof Δ (skip p) := by
  have rev : Proof Δ (.eq (.var 1) (.var 0)) :=
    Proof.replace (.eq (.var 0) (.var 1)) eq (.refl (.var 0))
  have l : (skip (skip p)).inst (.var 1) = p.lift := by
    unfold skip Form.inst Form.lift
    rw [twice, twice]
    apply congrArg (fun s => p.sub s)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have r : (skip (skip p)).inst (.var 0) = skip p := by
    unfold skip Form.inst
    rw [twice, twice]
    apply congrArg (fun s => p.sub s)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [← r]
  apply Proof.replace (skip (skip p)) rev
  rw [l]
  exact h

/-- P may quantify over all assignments and realizations. Its free index
is an object variable. The proof of the step is a single universal sequent. -/
theorem strong (A : OrderRules) (p : Form (n+1))
    (step : Proof Γ (.all (.imp (below p) p))) : Proof Γ (.all p) := by
  have z : Proof Γ ((below p).inst (.num 0)) := by
    rw [below_zero]
    apply Proof.gen
    apply Proof.intro
    exact .reductio (q := .lt (.var 0) (.num 0))
      ((Proof.here _ _).more _) (A.ltZ _)
  have s : Proof Γ (.all (.imp (below p) ((below p).sub (succSub n)))) := by
    rw [below_succ]
    let Δ := below p :: raiseCtx Γ
    have prev : Proof Δ (below p) := .here _ _
    have cur := (step.fresh.more (below p)).mp prev
    apply Proof.gen
    apply Proof.intro
    apply Proof.gen
    apply Proof.intro
    refine A.ltSplit (s := .var 0) (t := .var 1) (.here _ _) ?_ ?_
    · exact ((prev.fresh.more _).more _).mp (.here _ _)
    · exact swap p (.here _ _) (((A.wk cur).more _).more _)
  have b := ((Proof.base (.induction (below p))).mp z).mp s
  exact .gen (step.fresh.mp b.fresh)

/-- Only the code of a single successor condition is minimized. The
predicate may have unbounded quantifiers, as liveness does. -/
def first (p : Form (n+1)) : Form (n+1) :=
  .and p (below (.neg p))

theorem minimum (A : OrderRules) (p : Form (n+1)) :
    Proof Γ (.imp (.ex p) (.ex (first p))) := by
  apply Proof.intro
  apply Proof.negI (q := .all (.neg p))
  · apply strong A (.neg p)
    apply Proof.gen
    apply Proof.intro
    apply Proof.negI (q := first p)
    · exact .pair (.here _ _) ((Proof.here (below (.neg p)) _).more p)
    · have h := (Proof.here (.all (.neg (first p))) (.ex p :: Γ)).fresh
      exact (h.more (below (.neg p))).more p
  · exact (Proof.here (.ex p) Γ).more _

theorem leastAtEveryStep (A : OrderRules) (p : Form (n+2))
    (h : Proof Γ (.all (.ex p))) :
    Proof Γ (.all (.ex (first p))) :=
  .gen ((minimum A p).mp h.fresh)

#check minimum
#print axioms leastAtEveryStep
#check strong
#print axioms strong
end Code
end LTF.F.Internal
