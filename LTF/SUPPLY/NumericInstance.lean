import LTF.SUPPLY.NumericPayload
import LTF.H6.BlockRead
import LTF.H6.SubMatrix
import LTF.H.ReadTruth
import LTF.I.PrefixPA

/-! Return truth of an arbitrary closed instance to the original
parameter assignment. Both the prefix and the substitution certificate
may have nonstandard internal lengths. -/
namespace LTF.SUPPLY.Numeric
open Laver.Arith LTF.A.Model
open LTF.F.Internal
open LTF.A.Model.Cutoff

variable {M : Type} [Ops M] [IsPA M]

/-- Replace the empty suffix while preserving every witness entry.
The induction quantifies over all internal prefix codes. -/
theorem appendParameters (a k e : M) (h : Drops e k (num 0)) :
    ∃ z, Drops z k a ∧ H6.Special.Aligned a k z e := by
  let P := fun j : M => ∀ v, Drops v j (num 0) →
    ∃ z, Drops z j a ∧ H6.Special.Aligned a j z v
  have dp : Definable P := by
    unfold P Definable H6.Special.Aligned Gets
    repeat' first
      | apply H.dp_drops
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dt_add
      | apply dp_lt
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have all : P k := by
    apply induction_on k dp
    · intro v hv
      have eq : v = num 0 := (drops_zero.mp hv).symm
      rw [eq]
      exact ⟨a,drops_start a,H6.Special.root a⟩
    · intro j ih v hv
      obtain ⟨x,w,_,first⟩ := get_of_drop hv (zero_lt_succ j)
      have eq : pair x w = v := drops_zero.mp first
      rw [← eq] at hv ⊢
      obtain ⟨z,hz,align⟩ := ih w (drops_cons_iff.mp hv)
      exact ⟨pair x z,drops_next x hz,H6.Special.cons align x⟩
  exact all e h

private theorem seenLater {B c n : M} {k : Nat} {xs : List M}
    (h : H.Seen B c n k xs) : H.Seen B c (S n) k xs := by
  obtain ⟨i,hi,di⟩ := h
  exact ⟨i,lt_trans hi (lt_succ_self n),di⟩

/-- A positive result at one cutoff remains positive in any accurate
table where the same internal formula and assignment are available. -/
theorem holdsAtAvailable {c a B s u : M} (h : Holds c a)
    (acc : Accurate B B s u) (hc : lt c B) (ha : lt a B)
    (seen : mark s c a) : mark u c a := by
  have payload : H.Payload (pair (num 0) c) a :=
    ⟨a,num 0,c,rfl,drops_start a,h⟩
  obtain ⟨D,t,n,_,run,last⟩ := H.Payload.trace payload
  obtain ⟨row,read,step⟩ := run.2 n (lt_succ_self n)
  have eq := H.digit_unique read last
  subst row
  obtain ⟨j,p,z,code,drop,bit⟩ := step.root
  obtain ⟨rfl,rfl⟩ := pair_inj code
  have tail := run.drop (seenLater drop)
  have eq : z = a := (drops_zero.mp tail).symm
  rw [eq] at bit
  exact (run.correct acc ha hc seen (seenLater bit)).2.mp rfl

/-- Compare both sides at the common cutoff supplied by substitution.
The independent trace carries the old positive answer to that cutoff. -/
theorem sameBackward {x r y e : M} (same : H6.Special.Same x r y e)
    (h : Holds y e) : Holds x r := by
  obtain ⟨L,large⟩ := same
  let B := S L
  have sync := large B (lt_succ_self L)
  obtain ⟨s,u,_,_,acc⟩ := has_table B
  have marks := sync.2.2 s u acc.closed
  have target := holdsAtAvailable h acc sync.2.1.1 sync.2.1.2 marks.2.1
  have source : mark u x r := marks.2.2.mpr target
  refine ⟨B,sync.1.1,sync.1.2,?_⟩
  intro t _ v _ cl
  obtain ⟨seen,eq⟩ := H.agree acc cl sync.1.1 sync.1.2 marks.1
  exact ⟨seen,eq.mpr source⟩

/-- A true closed instance supplies a witness for the exact original
payload. Formation is already checked by the instance graph. -/
theorem instancePayload (ρ : Fin 3 → M) (t m b c : M)
    (inst : H6.Binders.InstanceAt (ext m (ext t ρ)) b)
    (tag : b = pair t c) (yes : I.Translate.PrefixPA.Accept t c (num 0)) :
    sat ρ I.datum.truth := by
  rw [H6.Binders.InstanceAt,sat_instanceGraph] at inst
  obtain ⟨l,_,_,k,p,q,src,dst,cert⟩ := inst
  have eq : pair k q = pair t c := dst.symm.trans tag
  obtain ⟨kt,qc⟩ := pair_inj eq
  subst k
  subst q
  obtain ⟨e,he,holds⟩ := yes
  obtain ⟨z,hz,align⟩ := appendParameters (ρ 1) t e he
  have source : Holds p z := sameBackward (H6.Special.substitution cert align) holds
  apply (sat_ex ..).mpr
  exact ⟨z,(payloadAt ρ z).mpr ⟨t,p,src,hz,source⟩⟩

/-- Consumer interface for the terminal empty-name and no-opening
arguments, with no assumption about arithmetic translation readback. -/
theorem noAcceptedInstance (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m b c : M) (inst : H6.Binders.InstanceAt (ext m (ext t ρ)) b)
    (tag : b = pair t c) : ¬ I.Translate.PrefixPA.Accept t c (num 0) := by
  intro yes
  exact noPayload ρ (ctx _ (.head _)) (instancePayload ρ t m b c inst tag yes)

#print axioms appendParameters
#print axioms holdsAtAvailable
#print axioms sameBackward
#print axioms instancePayload
#print axioms noAcceptedInstance
end LTF.SUPPLY.Numeric
