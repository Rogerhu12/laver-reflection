import LTF.E.BandCell
import LTF.E.TrialSync
import LTF.E.QueryLaw

/-! Extract all the hypotheses of the finite reading from D's trial checker.
This file concerns evaluation on ordinary natural numbers. -/
namespace LTF.E.Coded
open Laver Laver.Arith
open Laver.Certificate (digit)
open Laver.Arith.Term (num var)
open D.Internal
open D.Internal.Supply (Fields trial hide radix slots)
set_option maxRecDepth 4096
variable {n : Nat}

def unpacked (f : Fields n) : Data (Term n) :=
  ⟨f.w.s, f.w.H, f.w.M, f.B, f.w.P, f.X, f.w.left.code, f.w.right.code⟩

theorem fieldsInput (ρ : Env n) (f : Fields n) (h : f.checked.eval ρ) :
    f.z.eval ρ = ((unpacked f).ev ρ).trialCode ∧
    ∃ p u, Input ((unpacked f).ev ρ) (f.count.eval ρ + 1) p u := by
  rw [Fields.checked,Form.eval_and,Fields.common,Form.eval_and,Form.eval] at h
  refine ⟨h.1.1,?_⟩
  have facts := h.1.2
  have result := h.2
  simp only [Fields.facts,Supply.tableOK,Form.eval_and] at facts
  simp only [Window.result,Window.cells,Window.sends,Form.eval_and] at result
  obtain ⟨⟨hh,_⟩,⟨hs,_,_,hm⟩,⟨_,hb,ht⟩,col,_,us,ed⟩ := facts
  obtain ⟨_,⟨cell,_⟩,⟨hp,hf,_⟩,h0,_⟩ := result
  change 0 < f.w.s.eval ρ at hs
  change f.w.P.eval ρ < 2^f.w.s.eval ρ at hp
  rw [BForm.toForm_correct,validF_eval] at hm
  rw [read_eval _ _ _ _ _ hs] at hb h0
  rw [read_eval _ _ _ _ _ (show 0 < (radix f.w.s f.w.H).eval ρ from
    Nat.pow_pos hs)] at ht
  have hfix := (fixes_eval ρ f.w.s f.w.M f.w.P (Laver.Arith.next f.w.base)
    hs hm hp (by
      change f.w.base.eval ρ + 1 ≤ f.w.s.eval ρ
      rw [← hb]
      exact digit_lt hs _ _)).mp hf
  change Fix _ _ (f.w.base.eval ρ + 1) at hfix
  rw [← hb] at hfix
  have sync := trialSync ρ (Laver.Arith.next f.count) f.w.H f.w.s f.w.M f.B f.w.P f.X
    hs hm hp hfix col us ed
  obtain ⟨p,u,code,ok⟩ := bandCell ρ f.w.left f.w.s f.w.M f.w.base f.w.T f.w.t cell
  rw [← hb,← h0,← ht] at ok
  exact ⟨p,u,hs,hm,hh,sync,code,ok⟩

def original (n : Nat) : (k : Nat) → Env (n+k) → Env n
  | 0, ρ => ρ
  | k+1, ρ => original n k (fun i => ρ i.succ)

theorem unhide (n k : Nat) (p : Form (n+k)) (ρ : Env n)
    (h : (hide n k p).eval ρ) : ∃ σ, original n k σ = ρ ∧ p.eval σ := by
  induction k with
  | zero => exact ⟨ρ,rfl,h⟩
  | succ k ih =>
    obtain ⟨σ,e,t⟩ := ih (.ex p) h
    obtain ⟨x,hx⟩ := (Form.eval_ex ..).mp t
    exact ⟨push x σ,e,hx⟩

theorem trialInput (ρ : Env 2) (h : trial.eval ρ) :
    ∃ d p u, ρ 0 = d.trialCode ∧ Input d (ρ 1 + 1) p u := by
  obtain ⟨σ,rfl,ok⟩ := unhide 2 31 slots.checked ρ h
  obtain ⟨e,p,u,t⟩ := fieldsInput σ slots ok
  exact ⟨_,p,u,e,t⟩

theorem trialLaw (ρ : Env 8) (h : Supply.trial5.lift.lift.lift.eval ρ) :
    restriction.law.eval ρ := by
  have chk : trial.eval (push (ρ 3) (push (ρ 4) empty)) := by
    apply (Supply.trial5_eval (ρ 3) (ρ 4) (ρ 7) (ρ 6) (ρ 5)).mp
    simp only [Form.lift,Form.eval_sub] at h
    have same : (Sub.shift 5).pull ((Sub.shift 6).pull ((Sub.shift 7).pull ρ)) =
        push (ρ 3) (push (ρ 4) (push (ρ 5) (push (ρ 6) (push (ρ 7) empty)))) := by
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
    rwa [same] at h
  obtain ⟨_,_,_,r,t⟩ := trialInput _ chk
  exact t.law ρ r rfl

end LTF.E.Coded
