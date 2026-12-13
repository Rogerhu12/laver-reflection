import LTF.LZ.Signs
import LTF.LZ.Schemes
import LTF.L1.ZF

/-! Read the generated formula before closure and the actual output of
the primitive recursion. The formula, the matrix, the source and the
closed output remain four distinct PA slots throughout. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck LTF.B.Raw.ZACode
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.F.Internal (skip)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

theorem trueAt (σ : Fin 7 → M) (h : TrueCode (σ 0)) :
    sat σ Endpoint.Signs.truth := by
  obtain ⟨T,dT,ev⟩ := boolean (S (σ 0))
  have bound := lt_succ_self (σ 0)
  exact Signs.realize σ dT bound ev (h T dT _ bound ev)

omit [IsPA M] in
theorem witnesses {k : Nat} {body : B.Raw.A} (σ : Fin 11 → M)
    (ctx : SatCtx σ (opened r k body)) :
    σ 2 = one k (σ 1) ∧ Runs B.Raw.wf (σ 1) (num 1) ∧
      Runs body (σ 1) (σ 0) ∧ Runs closeA (σ 0) (σ 3) := by
  have h : sat σ (expanded k body) := ctx _ (.head _)
  simp only [expanded,sat_and,satGraph,sat] at h
  exact h

private theorem openValid (k : Nat) (body : B.Raw.A)
    (h : ∀ {N : Type} [Ops N] [IsPA N] {p u : N}, Runs body p u → TrueCode u) :
    Proof (opened r k body) (beforeClose r) := by
  apply I.consequence
  intro N _ _ σ ctx
  have hh : TrueCode (σ 0) := h (witnesses σ ctx).2.2.1
  change sat σ (skip (skip (skip (skip Endpoint.Signs.truth))))
  rw [skip,sat_sub,skip,sat_sub,skip,sat_sub,skip,sat_sub]
  exact trueAt _ hh

private theorem closeValid (k : Nat) (body : B.Raw.A)
    (h : ∀ {N : Type} [Ops N] [IsPA N] {p u : N}, Runs body p u → TrueCode u) :
    Closure r k body := by
  unfold Closure
  apply I.consequence
  intro N _ _ σ ctx _
  obtain ⟨_,_,gen,closure⟩ := witnesses σ ctx
  have hh : TrueCode (σ 3) := closeTrue closure (h gen)
  change sat σ (skip Endpoint.Signs.truth).lift.lift.lift
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,skip,sat_sub]
  exact trueAt _ hh

theorem separation : Proof (opened r 7 sepA) (beforeClose r) :=
  openValid 7 sepA @sepTrue

theorem closeSep : Closure r 7 sepA := closeValid 7 sepA @sepTrue

theorem replacement : Proof (opened r 8 replA) (beforeClose r) :=
  openValid 8 replA @replTrue

theorem closeRepl : Closure r 8 replA := closeValid 8 replA @replTrue

theorem sepCase : BodyCase r 7 sepA := closeCase separation closeSep
theorem replCase : BodyCase r 8 replA := closeCase replacement closeRepl

end LTF.LZ
