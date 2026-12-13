import LTF.B.Classify
import LTF.B.Uniform
import LTF.B.FinalRows
import LTF.B.Graph
import LTF.B.Target
import LTF.B.Equations

/-! Public API and regression tests. Symbolic tests avoid evaluation of
giant natural numbers while exercising constructor and rejection equations. -/
namespace LTF.B
open Laver.Arith Internal

example : Form 2 := prfTE

example (q : Nat) : ¬prfTE.eval (push 0 (push q empty)) := by
  rw [prfTE_iff,Prf_TE,Prf_iff]
  rintro ⟨p,a,e,_,h⟩
  cases p with
  | nil => simp [check,refAt] at h
  | cons l p => exact cons_ne_zero _ _ e.symm

example (m : Nat) (a : Fm) (h : a ≠ instanceAt embedding m) (q : Nat) :
    ¬prfTE.eval (push (tapeCode (single (.scheme m) a)) (push q empty)) :=
  fun g => h ((prfTE_scheme m a q).mp g).1

example (x y : Nat) (a : Fm) (h : a.safe x y = false) (q : Nat) :
    ¬prfTE.eval (push (tapeCode (single (.inst x y a) (.imp (.all x a) (a.sub x y))))
      (push q empty)) := by
  rw [single,tapeCode_cons,prfTE_row]
  simp only [Line.ok,Origin.read,h,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
    reduceCtorEq,false_and,and_false,not_false_eq_true]

example (i j : Nat) (a b : Fm) (q : Nat) :
    ¬prfTE.eval (push (tapeCode [⟨b,.mp i j a⟩]) (push q empty)) := by
  rw [tapeCode_cons,prfTE_row]
  simp [Line.ok,refAt]

example (c : UpperInput) :
    PA (.all (.ex (.ex (.and (outputGraph c (.var 2) (.var 1) (.var 0))
      (.and (sigmaAt (.var 2) (.var 0)) (applyPrf (.var 1) (.var 0))))))) := by
  rw [applyPrf_eq]
  exact target_PA c

#check CInput.correct
#check prfTE
#check prfTE_iff
#check prfTE_row
#check prfTE_scheme
#check prfTE_two
#check prfTE_primitive
#check scheme_PA
#check scan_implies_prf
#check agree_ground
#check row_ground
#check scheme_ground
#check relabel_iff
#check relabel_ground
#check Raw.A.computes
#check generated_binary
#check dGraph_spec
#check dGraph_total
#check sigmaAt_eval
#check target_PA
#check Last.plusTwo
#check Last.attach_eq
#check Last.advance
#check finalRows_PA
#check uniform
#print axioms Raw.verify_iff
#print axioms Raw.A.computes
#print axioms prfTE_iff
#print axioms prfTE_primitive
#print axioms prfTE_row
#print axioms prfTE_scheme
#print axioms scheme_PA
#print axioms scan_implies_prf
#print axioms agree_ground
#print axioms row_ground
#print axioms scheme_ground
#print axioms relabel_iff
#print axioms relabel_ground
#print axioms generated_binary
#print axioms dGraph_spec
#print axioms dGraph_total
#print axioms sigmaAt_eval
#print axioms target_PA
#print axioms finalRows_PA
#print axioms uniform
#print axioms ArithGraph.translate_subst
end LTF.B

#check LTF.B.generator_PA
#print axioms LTF.B.generator_PA
#check LTF.B.prfTE_spec
#print axioms LTF.B.prfTE_spec
#check LTF.B.classify
#print axioms LTF.B.classify
