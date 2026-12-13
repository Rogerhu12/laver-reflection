import LTF.H.WriteTruth
import LTF.H.Total
import LTF.H.Agree

/-! # Reading a trace back into every closed table

Formation supplies the additional endpoint at each bounded quantifier.
The true bit read from an arbitrary trace in the accurate table then
persists in every closed table at the chosen cutoff. -/
namespace LTF.H
open LTF.A.Model
open LTF.I.Direct (independent implementation ReadTruth)

variable {M : Type} [Ops M] [IsPA M] {b a z k l : M}

private theorem compose_drop (d : Drops z k a) (len : Drops a l (num 0)) :
    Drops z (add l k) (num 0) := by
  let P := fun j => ∀ t, Drops a j t → Drops z (add j k) t
  have dp : Definable P := by
    have d₁ := drops_def a
    have d₂ := drops_def z
    unfold P
    definable
  suffices s : P l from s _ len
  apply induction_on l dp
  · intro t ht
    rw [zero_add,drops_zero.mp ht]
    exact d
  · intro j ih t ht
    obtain ⟨x,_,_,_,_,hd⟩ := drops_pair.mp ht
    rw [succ_add]
    exact advance (ih _ hd)

private theorem seen_succ {B c n : M} {k : Nat} {xs : List M}
    (h : Seen B c n k xs) : Seen B c (S n) k xs := by
  obtain ⟨i,hi,di⟩ := h
  exact ⟨i,lt_trans hi (lt_succ_self _),di⟩

theorem TraceEval.payload (tr : TraceEval b a) (len : Drops a l (num 0))
    (f : Formed b l) : Payload b a := by
  obtain ⟨B,c,n,_,run,d⟩ := tr
  obtain ⟨r,dt,st⟩ := run.2 n (lt_succ_self _)
  have eq := digit_unique dt d
  subst r
  obtain ⟨k,p,z,hb,drop,bit⟩ := st.root
  have hd := run.drop (seen_succ drop)
  rw [hb] at f
  obtain ⟨D,hp,hz,all⟩ := available f (compose_drop hd len)
  obtain ⟨s,u,_,_,acc⟩ := has_table D
  have hs := all s u acc.closed
  have ht := (run.correct acc hz hp hs (seen_succ bit)).2.mp rfl
  refine ⟨z,k,p,hb,hd,D,hp,hz,?_⟩
  intro t _ r _ cl
  obtain ⟨mt,eq⟩ := agree acc cl hp hz hs
  exact ⟨mt,eq.mpr ht⟩

/-- The two certificate predicates agree for the original formula and assignment.
No restriction is placed on the length, syntax depth, or witness codes. -/
theorem payload_iff_trace (len : Drops a l (num 0)) (f : Formed b l) :
    Payload b a ↔ TraceEval b a :=
  ⟨Payload.trace,fun tr => tr.payload len f⟩

theorem read_payload (ρ : Fin 3 → M) (h : sat ρ implementation.shape)
    (tr : TraceEval (ρ 2) (ρ 1)) : sat ρ implementation.truth := by
  apply (implementation_truth ρ).mpr
  change sat ρ (A.Outer.shape (.var 2) (.var 1)) at h
  rw [A.Outer.shape, sat_ex] at h
  obtain ⟨l,hl⟩ := h
  rw [sat_and,sat_len,sat_formed,val_lift,val_lift] at hl
  exact (payload_iff_trace (l := l) hl.1 hl.2).mpr tr

/-- The eighth argument of `target_iff`. -/
theorem readTruthRev : ReadTruth implementation independent := by
  apply close_truth
  intro D ops pa b a d e
  simp only [sat, sat_lift, sat_sub]
  intro form truth
  exact read_payload _ form ((independent_truth _).mp truth).2

end LTF.H
