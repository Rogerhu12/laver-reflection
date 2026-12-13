import LTF.H.WriteMatrix
import LTF.H.Saturate
import LTF.H.Formation
import LTF.A.Table
import LTF.A.SubInterpret

/-! # Reading the implementation's payload into an independent trace

The prefix length k and witness list z are internal. The implementation
ranges over all closed tables. We specialize it at the table obtained by
the PA construction at its very own cutoff. -/
namespace LTF.H
open LTF.A.Model
open Laver.Arith (Form Proof PA)
open LTF.I.Direct (independent implementation ReadTruth)

variable {M : Type} [Ops M] [IsPA M] {b a : M}

def Payload (b a : M) := ∃ z k p, b = pair k p ∧ Drops z k a ∧ Holds p z

private theorem test_truth {n : Nat} (e : Fin n → M) (p z : A.Tm n) :
    Inst.test e (A.truthBdG p z) ↔ Holds (tv e p) (tv e z) :=
  sat_truthBdG e p z

theorem implementation_truth (e : Fin 3 → M) :
    sat e implementation.truth ↔ Payload (e 2) (e 1) := by
  change sat e (A.Outer.truth (.var 2) (.var 1)) ↔ _
  rw [A.Outer.truth, sat_ex, Payload]
  apply exists_congr
  intro z
  rw [A.Outer.payload, A.Outer.tri, sat_sub, ← Inst.test]
  simp only [A.payloadG, Inst.test_ex, Inst.test_conj, Inst.test_eq, Inst.test_toFm,
    bv_drop, test_truth, tv_pair, tv_var, tv_wk]
  rfl

theorem Payload.trace (h : Payload b a) : TraceEval b a := by
  obtain ⟨z,k,p,hb,hd,D,hp,hz,all⟩ := h
  obtain ⟨s,u,ls,lu,acc⟩ := has_table D
  obtain ⟨hs,ht⟩ := all s ls u lu acc.closed
  have ha := lt_of_le_of_lt (lt_succ.mp hd.2.1) hz
  obtain ⟨B,fit,hr⟩ := room b a D ha
  obtain ⟨c,n,run,sat⟩ := saturate fit.base
  have bd := sat.matrix run fit acc hp hz hs (v := num 1) ⟨.inr rfl,iff_of_true rfl ht⟩
  have st : EvalStep (Seen B c n) (pack 3 [b,a]) :=
    .inr (.inr (.inr ⟨b,a,rfl,k,p,z,hb,sat.drop fit hz hd,bd⟩))
  exact ⟨B,_,n,fit.base,run.append fit.base hr st,push_last run.1 hr⟩

theorem close_truth {p : Form 4}
    (h : ∀ (D : Type) [Ops D] [IsPA D] (b a d e : D),
      sat (ext e (ext d (ext a (ext b Fin.elim0)))) p) : Proof [] p := by
  have d : PA (.all (.all (.all (.all p)))) := by
    apply completeness
    intro D ops pa
    exact h D
  exact d.fresh.fresh.fresh.fresh

/-- The fourth argument of `target_iff`, with arbitrary values in both tape slots. -/
theorem readTruth : ReadTruth independent implementation := by
  apply close_truth
  intro D ops pa b a d e
  simp only [sat, sat_lift, sat_sub]
  intro form truth
  exact (independent_truth _).mpr ⟨form,((implementation_truth _).mp truth).trace⟩

end LTF.H
