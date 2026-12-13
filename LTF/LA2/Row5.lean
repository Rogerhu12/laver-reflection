import LTF.LA2.Direct
import LTF.LA2.Invalid

/-! Reject every direct row with a reflexivity annotation. Neither its
conclusion, variable, tape nor the position in d is specialized. -/
namespace LTF.LA2.Scan
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Internal (nodeT)
open LTF.Endpoint (r)
open LTF.I.Lines (suffix valid)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {o c : M}

private theorem different {k : Nat} {xs : List M} {i : M}
    (e : H.pack k xs = H.pack 5 [i]) (ne : k ≠ 5) : False :=
  ne (num_inj.mp (pair_inj e).1)

theorem diagonalOf (h : Checker.Cases o c) (i : M)
    (e : o = H.pack 5 [i]) : c = diag i := by
  cases h with
  | refl x =>
    have ex : x = i := (pair_inj (pair_inj e).2).1
    rw [ex]
    rfl
  | _ => exact (different e (by decide)).elim

def tag5 : Form 7 :=
  .ex (I.Instruction.starts (.var 1) (nodeT 0 [nodeT 5 [.var 0]]))

private theorem checked :
    Proof [] (.imp L1.ZFStep.directLane (B.prfAt (.var 1) (.var 0))) :=
  .intro (B.Raw.unionL (.here _ _))

omit [IsPA M] in
theorem tagAt (ρ : Fin 7 → M) (ht : sat ρ tag5) :
    ∃ i q p, ρ 0 = row q (one 0 (one 5 i)) p := by
  simp only [tag5,I.Instruction.starts,sat_ex,sat] at ht
  exact ht

private theorem conclusionAt (ρ : Fin 7 → M) (q i p c : M)
    (ht : ρ 0 = row q (one 0 (one 5 i)) p)
    (hc : sat (ext c ρ) L1.ZFStep.directLane) : c = diag i := by
  rw [L1.ZFStep.directLane,satGraph,valPair] at hc
  change Runs (B.Raw.verify B.embedding) (pair (ρ 0) c) (num 1) at hc
  rw [ht] at hc
  have h := directCases (i := num 5) (b := pair i (num 0)) (p := p)
    (q := q) (c := c) (small (i := 5) (by decide)) hc
  exact diagonalOf h.2 i rfl

omit [IsPA M] in
theorem moveClaim (ρ : Fin 7 → M) (c i : M) (eq : c = diag i)
    (pr : sat (ext c ρ) (B.prfAt (.var 1) (.var 0))) :
    sat ρ hasReflexive := by
  subst c
  rw [hasReflexive,sat_ex]
  refine ⟨i,(I.Lines.prf (ext i ρ) (.var 1) (nodeT 0 [.var 0,.var 0])).mpr ?_⟩
  exact (I.Lines.prf (ext (diag i) ρ) (.var 1) (.var 0)).mp pr

theorem extracts : Proof [tag5,.ex L1.ZFStep.directLane] hasReflexive := by
  apply I.consequence
  intro N o a ρ g
  obtain ⟨i,q,p,ht⟩ := tagAt ρ (g _ (.head _))
  obtain ⟨c,hc⟩ := (sat_ex ρ L1.ZFStep.directLane).mp (g _ (.tail _ (.head _)))
  exact moveClaim ρ c i (conclusionAt ρ q i p c ht hc) (sound checked (ext c ρ) hc)

theorem invalid :
    Proof [suffix,tag5,.ex L1.ZFStep.directLane] (.neg (valid r.truth)) := by
  apply Proof.negI (q := hasReflexive)
  · exact (extracts.more _).more _
  · have v := Proof.here (valid r.truth) [suffix,tag5,.ex L1.ZFStep.directLane]
    exact ((incompatible.weak (by intro _ h; cases h)).mp v).mp ((Proof.here _ _).more _)

#print axioms extracts
#print axioms invalid
end LTF.LA2.Scan
