import LTF.E.RecordCode
import LTF.D.Codec

/-! Standard interpretations of the two codes and field extraction. -/
namespace LTF.E.Coded
open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Code (cons)
open LTF.D.Internal.Supply (hide)
variable {n : Nat}

set_option maxRecDepth 4096

def Data.trialCode (d : Data Nat) :=
  cons d.s (cons d.H (cons d.M (cons d.B (cons d.P (cons d.X
    (cons d.left (cons d.right 0)))))))

def Data.recordCode (d : Data Nat) :=
  cons d.s (cons d.H (cons d.M (cons d.B (cons d.X
    (cons 3 (cons 4 (cons d.P (cons d.left (cons 1 (cons 2 0))))))))))

private theorem cons_injective {a b c d : Nat} : cons a b = cons c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg D.Code.hd h, by simpa using congrArg D.Code.tl h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem Data.unique {d e : Data Nat} (h : d.trialCode = e.trialCode) : d = e := by
  cases d
  cases e
  simp only [trialCode, cons_injective] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩
  rfl

def Data.env (d : Data Nat) (ρ : Env n) : Env (n+8) :=
  push d.right (push d.left (push d.X (push d.P (push d.B (push d.M (push d.H (push d.s ρ)))))))

theorem hide8 (ρ : Env n) (p : Form (n+8)) :
    (hide n 8 p).eval ρ ↔ ∃ d : Data Nat, p.eval (d.env ρ) := by
  simp only [hide, Form.eval_ex]
  constructor
  · rintro ⟨s,H,M,B,P,X,c,e,h⟩
    exact ⟨⟨s,H,M,B,P,X,c,e⟩,h⟩
  · rintro ⟨d,h⟩
    exact ⟨_,_,_,_,_,_,_,_,h⟩

theorem record_eval (ρ : Env 8) (Z : Nat) :
    record.eval (push Z ρ) ↔ ∃ d : Data Nat, ρ 3 = d.trialCode ∧ Z = d.recordCode := by
  simp only [record, onTriple, Form.eval_sub, rawRecord, hide8]
  apply exists_congr
  intro d
  rw [Data.equations, Form.eval_and]
  rfl

theorem record_exact (ρ : Env 8) (Z : Nat) {d : Data Nat} (r : ρ 3 = d.trialCode) :
    record.eval (push Z ρ) ↔ Z = d.recordCode := by
  rw [record_eval]
  constructor
  · rintro ⟨e,he,h⟩
    rwa [Data.unique (he.symm.trans r)] at h
  · exact fun h => ⟨d,r,h⟩

def up8 (t : Term n) := t.lift.lift.lift.lift.lift.lift.lift.lift

theorem eval_up8 (ρ : Env n) (d : Data Nat) (t : Term n) :
    (up8 t).eval (d.env ρ) = t.eval ρ := by
  simp only [up8,Data.env,Term.eval_lift]

/-- A field lookup binds the eight entries of the original trial.
The table and path used by different lookups are unique. -/
def lookup (r : Term n) (p : Form (n+8)) : Form n :=
  hide n 8 (.and (.eq (up8 r) (fields n).trialTerm) p)

theorem lookup_eval (ρ : Env n) (r : Term n) (p : Form (n+8))
    {d : Data Nat} (eq : r.eval ρ = d.trialCode) :
    (lookup r p).eval ρ ↔ p.eval (d.env ρ) := by
  rw [lookup, hide8]
  simp only [Form.eval_and, Form.eval, eval_up8, eq]
  change (∃ e : Data Nat, d.trialCode = e.trialCode ∧ p.eval (e.env ρ)) ↔ _
  constructor
  · rintro ⟨e,h,hp⟩
    rwa [Data.unique h]
  · exact fun h => ⟨d,rfl,h⟩

end LTF.E.Coded
