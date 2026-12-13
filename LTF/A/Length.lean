import LTF.A.Compile
import LTF.A.Complete
import LTF.A.Drop

/-!
# Assignment length inside the shared PA

The first constructor is exposed in the graph. A nonempty code must
come with a head, a tail and an exact ending index of that tail. Thus
arbitrary symbolic heads are allowed when constructing a singleton
inside PA, and only the closed computation on the empty tail uses
bounded completeness.
-/
namespace LTF.A.Outer
open Laver.Arith

variable {n m : Nat} {Γ : Context n}

def consT (x y : Term n) : Term n :=
  .mul (.pow (.num 2) x) (.add (.mul (.num 2) y) (.num 1))

@[simp] theorem consT_sub (x y : Term n) (s : Laver.Arith.Sub n m) :
    (consT x y).sub s = consT (x.sub s) (y.sub s) := rfl

@[simp] theorem consT_eval (ρ : Laver.Arith.Env n) (x y : Term n) :
    (consT x y).eval ρ = Code.cons (x.eval ρ) (y.eval ρ) := rfl

namespace Length

def lastDrop : BForm 2 := (dropG (.var 0) (.var 1) .zero).out

def args (y l : Term n) : Laver.Arith.Sub 2 n := Fin.cases y (fun _ => l)

theorem args_sub (y l : Term n) (s : Laver.Arith.Sub n m) :
    compose s (args y l) = args (y.sub s) (l.sub s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem eval_lastDrop (ρ : Laver.Arith.Env 2) :
    lastDrop.eval ρ ↔ Code.length (ρ 0) = ρ 1 := by
  rw [lastDrop, Bd.eval_out, dropG_spec]
  simp only [Tm.eval, Code.drop_eq_zero]
  exact ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => ⟨Nat.le_of_eq h.symm,Nat.le_of_eq h⟩⟩

end Length

/-- The exact suffix graph at the empty suffix, rejecting overlong drops. -/
def endDrop (a k : Term n) : Form n :=
  Length.lastDrop.toForm.sub (Length.args a k)

theorem endDrop_sub (a k : Term n) (s : Laver.Arith.Sub n m) :
    (endDrop a k).sub s = endDrop (a.sub s) (k.sub s) := by
  rw [endDrop, endDrop, form_comp, Length.args_sub]

theorem endDrop_spec (ρ : Laver.Arith.Env n) (a k : Term n) :
    (endDrop a k).eval ρ ↔ Code.length (a.eval ρ) = k.eval ρ := by
  rw [endDrop, Form.eval_sub, BForm.toForm_correct, Length.eval_lastDrop]
  rfl

theorem endDrop_num (a : Nat) : Proof Γ (endDrop (.num a) (.num (Code.length a))) := by
  have h : PA (endDrop (.num a) (.num (Code.length a))) := by
    exact complete Length.lastDrop (Length.args (.num a) (.num (Code.length a)))
      ((Length.eval_lastDrop _).mpr rfl)
  have k := proof_sub h (show Laver.Arith.Sub 0 n from Fin.elim0)
  rw [endDrop_sub] at k
  exact k.closed

/-- Either the code and length both vanish, or remove one head and check
that the remaining code ends exactly after the remaining number of slots. -/
def len (a k : Term n) : Form n :=
  .imp (.neg (.and (.eq a (.num 0)) (.eq k (.num 0))))
    (.ex (.ex (.ex
      (.and (.eq a.lift.lift.lift (consT (.var 2) (.var 1)))
        (.and (.eq k.lift.lift.lift (next (.var 0))) (endDrop (.var 1) (.var 0)))))))

theorem len_sub (a k : Term n) (s : Laver.Arith.Sub n m) :
    (len a k).sub s = len (a.sub s) (k.sub s) := by
  simp only [len, Form.and, Form.ex, Form.sub, Term.sub, consT_sub, endDrop_sub,
    next, lift_sub]
  rfl

theorem len_spec (ρ : Laver.Arith.Env n) (a k : Term n) :
    (len a k).eval ρ ↔ Code.length (a.eval ρ) = k.eval ρ := by
  simp only [len, Form.eval_and, Form.eval_ex, Form.eval, endDrop_spec,
    Term.eval_lift, consT_eval, Term.eval, next]
  change ((¬(a.eval ρ = 0 ∧ k.eval ρ = 0)) → ∃ x y l,
    a.eval ρ = Code.cons x y ∧ k.eval ρ = l+1 ∧ Code.length y = l) ↔ _
  constructor
  · intro h
    by_cases e : a.eval ρ = 0 ∧ k.eval ρ = 0
    · rw [e.1,e.2,Code.length_zero]
    · obtain ⟨x,y,l,hc,hk,hl⟩ := h e
      rw [hc,hk,Code.length_cons,hl]
  · intro h hn
    have hne : a.eval ρ ≠ 0 := fun e => hn ⟨e,h.symm.trans ((Code.length_eq_zero _).mpr e)⟩
    exact ⟨_,_,_,(Code.cons_head_tail hne).symm,
      h.symm.trans ((congrArg Code.length (Code.cons_head_tail hne).symm).trans
        (Code.length_cons _ _)), rfl⟩

theorem len_nil : Proof Γ (len (.num 0) (.num 0)) := by
  apply Proof.intro
  exact explode (.pair (.refl _) (.refl _)) (.here _ _)

theorem len_cons_aux (x y l k : Term n) (hk : Proof Γ (.eq k (next l)))
    (h : Proof Γ (endDrop y l)) : Proof Γ (len (consT x y) k) := by
  apply Proof.intro
  apply Proof.exI x
  apply Proof.exI y
  apply Proof.exI l
  have hx₂ : (Laver.Arith.Sub.plug x).up.up 2 = x.lift.lift := rfl
  have hx₁ : (Laver.Arith.Sub.plug x).up.up 1 = .var 1 := rfl
  have hy₁ : (Laver.Arith.Sub.plug y).up 1 = y.lift := rfl
  simp only [Form.inst, Form.and, Form.sub, endDrop_sub, Term.sub, consT_sub,
    lift_sub, lift_plug, next, hx₂, hx₁, hy₁]
  exact .pair (.refl _) (.pair (hk.more _) (h.more _))

theorem len_cons_from_drop (x y l : Term n) (h : Proof Γ (endDrop y l)) :
    Proof Γ (len (consT x y) (next l)) :=
  len_cons_aux x y l _ (.refl _) h

theorem len_singleton (x : Term n) :
    Proof Γ (len (consT x (.num 0)) (.num 1)) := by
  apply len_cons_aux x (.num 0) (.num 0) _ (.base (.numeral 0))
  simpa only [Code.length_zero] using endDrop_num (Γ := Γ) 0

end LTF.A.Outer
