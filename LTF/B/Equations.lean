import LTF.B.Predicate

/-!
# Ground equations and the direction from direct scanning

The outer equivalences below concern derivability of ground atoms.
Only scan_implies_prf is a universally closed implication inside PA.
-/
namespace LTF.B
open Laver.Arith Internal

def scanAt (r q : Term n) : Form n :=
  (Raw.verify embedding).graph (pairT r q) (.num 1)

theorem scanForm_sub (s : Sub 2 n) :
    scanForm.sub s = scanAt (s 0) (s 1) := by
  rw [scanForm,Raw.A.binary,Raw.A.sub_graph,sub_pairT]
  rfl

theorem scan_implies_prf :
    PA (.all (.all (.imp (scanAt (.var 1) (.var 0)) (prfAt (.var 1) (.var 0))))) :=
  .gen (.gen (.intro (Raw.unionL (.here _ _))))

theorem scanAt_eval (ρ : Env n) (r q : Term n) :
    (scanAt r q).eval ρ ↔ Prf_TE (r.eval ρ) (q.eval ρ) = true := by
  rw [scanAt,(Raw.verify embedding).spec,eval_pairT,Term.eval,eq_comm (a := 1)]
  exact Raw.verify_iff embedding _ _

theorem scan_ground (r q : Nat) :
    PA (scanAt (.num r) (.num q)) ↔ Prf_TE r q = true := by
  constructor
  · intro h
    exact (scanAt_eval empty (.num r) (.num q)).mp (h.sound empty (by simp [Holds]))
  · exact Raw.scan_num

theorem prf_ground (r q : Nat) :
    PA (prfAt (.num r) (.num q)) ↔ Prf_TE r q = true := by
  constructor
  · intro h
    exact (prfAt_eval empty (.num r) (.num q)).mp (h.sound empty (by simp [Holds]))
  · exact prf_num

theorem agree_ground (r q : Nat) :
    PA (prfAt (.num r) (.num q)) ↔ PA (scanAt (.num r) (.num q)) :=
  (prf_ground r q).trans (scan_ground r q).symm

theorem row_ground (l : Line) (p : Tape) (q : Nat) :
    PA (prfAt (.num (cons l.code (tapeCode p))) (.num q)) ↔
      scan TE p = true ∧ l.ok TE p = true ∧ q = l.out.code :=
  (prf_ground ..).trans ((prfTE_iff ..).symm.trans (prfTE_row l p q))

theorem scheme_ground (m : Nat) (a : Fm) (q : Nat) :
    PA (prfAt (.num (tapeCode (single (.scheme m) a))) (.num q)) ↔
      a = instanceAt embedding m ∧ q = a.code :=
  (prf_ground ..).trans ((prfTE_iff ..).symm.trans (prfTE_scheme m a q))

end LTF.B
