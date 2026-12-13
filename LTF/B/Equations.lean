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

/-- An index can be recovered from the formula alone, independently
of a scheme annotation supplied by a proof line. -/
theorem nm_inj (x : Nat) {k m : Nat} (h : nm k x = nm m x) : k = m := by
  induction k generalizing x m with
  | zero =>
    cases m with
    | zero => rfl
    | succ => simp [nm, emptyAt, pack] at h
  | succ k ih =>
    cases m with
    | zero => simp [nm, emptyAt, pack] at h
    | succ m =>
      simp only [nm,pack,Fm.neg.injEq,Fm.all.injEq,Fm.imp.injEq,
        true_and,and_true] at h
      exact congrArg Nat.succ (ih _ h)

theorem instanceAt_inj (e : Unary) {k m : Nat} (h : instanceAt e k = instanceAt e m) :
    k = m := by
  simp only [instanceAt,pack,Fm.neg.injEq,Fm.all.injEq,Fm.imp.injEq,
    true_and,and_true] at h
  exact nm_inj _ h

/-- Keep the displayed scheme instance, all earlier lines, and the final
MP unchanged. Only the certificate of the penultimate line varies. -/
def relabel (c : UpperInput) (k m : Nat) : Tape :=
  let a := instanceAt embedding (k+2)
  applyMP (reduction c k) (single (.scheme m) a) a (instanceAt sigmaHat k)

theorem relabel_eq (c : UpperInput) (k : Nat) : relabel c k (k+2) = generate c k := rfl

theorem relabel_iff (c : UpperInput) (k m q : Nat) :
    prfTE.eval (push (tapeCode (relabel c k m)) (push q empty)) ↔
      m = k+2 ∧ q = sigmaCode k := by
  constructor
  · intro h
    rw [relabel,applyMP,tapeCode_cons,prfTE_row] at h
    have hs := h.1
    rw [single,List.cons_append,List.nil_append,scan,Bool.and_eq_true] at hs
    have hrow := hs.2
    simp only [Line.ok,Origin.read,TE,decide_eq_true_eq,Option.some.injEq] at hrow
    exact ⟨instanceAt_inj embedding hrow, h.2.2⟩
  · rintro ⟨rfl,rfl⟩
    exact (prfTE_iff ..).mpr (generator_nat c k)

/-- Derivability on numerals, including the rejection direction. -/
theorem relabel_ground (c : UpperInput) (k m q : Nat) :
    PA (prfAt (.num (tapeCode (relabel c k m))) (.num q)) ↔
      m = k+2 ∧ q = sigmaCode k :=
  (prf_ground ..).trans ((prfTE_iff ..).symm.trans (relabel_iff c k m q))

end LTF.B
