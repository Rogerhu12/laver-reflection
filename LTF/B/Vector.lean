import LTF.B.Bind
namespace LTF.B.Internal
open Laver.Arith
variable {k l m n w : Nat}
abbrev VSub (s : Sub n m) (v : Vec w n) : Vec w m := fun i => (v i).sub s
def slots (n : Nat) : (w : Nat) → Vec w (n+w)
  | 0 => Fin.elim0
  | i+1 => extend (.var 0) (bump (slots n i))

def upN (w : Nat) (a : Term n) : Term (n+w) :=
  match w with
  | 0 => a
  | j+1 => (upN j a).lift

theorem upper_sub (s : Sub n m) (w : Nat) (a : Term n) :
    (upN w a).sub (stack s w) = upN w (a.sub s) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [upN,upN,stack,show under (stack s w) = (stack s w).up from rfl,
      up_term,ih]

@[simp] theorem slot_sub (s : Sub n m) (w : Nat) :
    VSub (stack s w) (slots n w) = slots m w := by
  induction w with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ i ih =>
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · rfl
    · have e := congrFun ih a
      simp only [VSub,slots,extend,bump,Fin.cases_succ,stack]
      change Term.sub (stack s i).up _ = _
      rw [up_term]; exact congrArg Term.lift e

@[simp] theorem upper_join (s : Sub n m) (v : Vec w m) (a : Term n) :
    (upN w a).sub (join s w v) = a.sub s := by
  induction w with
  | zero => rfl
  | succ i ih =>
    have e (t : Term (n+i)) (u : Term m) (r : Sub (n+i) m) :
        t.lift.sub (extend u r) = t.sub r := by
      rw [← shift_term,seqTerm]
      congr 1
    rw [upN,join,e,ih]

@[simp] theorem slot_join (s : Sub n m) (v : Vec w m) :
    VSub (join s w v) (slots n w) = v := by
  induction w with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ i ih =>
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · rfl
    · simp only [VSub,slots,extend,bump,Fin.cases_succ]
      rw [← shift_term,seqTerm]
      have e : seqS (Sub.shift (n+i)) (join s (i+1) v) = join s i (fun j => v j.succ) := by
        funext z
        simp [seqS, Term.sub, Sub.shift, join, extend]
      erw [e]
      exact congrFun (ih _) a

@[simp] theorem tId (u : Term n) : u.sub (ids n) = u := by
  induction u <;> simp only [Term.sub, *] <;> rfl

/-- A family of formulas stable under every simultaneous substitution. -/
structure Rel (w : Nat) where
  atV : {n : Nat} → Term n → Vec w n → Form n
  subst : ∀ {n m} (s : Sub n m) (x : Term n) (v : Vec w n),
    (atV x v).sub s = atV (x.sub s) (VSub s v)

namespace Rel
variable (P : Rel w)
def someV (x : Term n) := bind true n w (P.atV (upN w x) (slots n w))

theorem sub_someV (s : Sub n m) (x : Term n) :
    (P.someV x).sub s = P.someV (x.sub s) := by
  rw [someV,someV,bind_sub,P.subst,upper_sub,slot_sub]

theorem introV {Γ : Context n} (x : Term n) (v : Vec w n)
    (p : Proof Γ (P.atV x v)) : Proof Γ (P.someV x) := by
  have h := exGive (Γ := Γ) (ids n) v (P.atV (upN w x) (slots n w))
  rw [formIds,P.subst,upper_join,slot_join,tId] at h
  exact h p

end Rel

theorem exElimN (w : Nat) (p : Form (n+w)) (q : Form n) (Γ : Context n)
    (h : Proof Γ (bind true n w p))
    (d : Proof [p] (q.sub (fun i => upN w (.var i)))) : Proof Γ q := by
  induction w with
  | zero =>
    change Proof [p] (q.sub (ids n)) at d
    rw [formIds] at d
    exact Proof.mp (Proof.intro d).closed h
  | succ w ih =>
    let s : Sub n (n+w) := fun i => upN w (.var i)
    have e : q.sub (fun i => upN (w+1) (.var i)) = (q.sub s).lift := by rw [lift_sub]; rfl
    rw [e] at d
    apply ih (.ex p) h
    exact Proof.exE (.here _ _) (Proof.weak d (by simp))

theorem Rel.elimV (P : Rel w) (x : Term n) (q : Form n)
    (d : ∀ {m} (s : Sub n m) (v : Vec w m),
        Proof [P.atV (x.sub s) v] (q.sub s)) {Γ : Context n}
    (h : Proof Γ (P.someV x)) : Proof Γ q := by
  refine exElimN w _ _ _ h ?_
  have z (a : Term n) : a.sub (fun i => upN w (.var i)) = upN w a := by
    clear d h P
    induction w with
    | zero => exact tId a
    | succ i ih =>
      rw [upN, ← ih, ← shift_term, seqTerm]
      congr 1
      funext j
      exact (shift_term _).symm
  have g := d (fun i => upN w (.var i)) (slots n w)
  rw [z] at g
  exact g
end LTF.B.Internal
