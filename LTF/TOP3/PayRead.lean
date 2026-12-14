import LTF.TOP3.PayClosed
import LTF.TOP3.ThresholdUse
import LTF.TOP3.PriorLiteral

/-! T3-R. No distinguished branch survives at any threshold. In the
residual fixed-height problem the host now requires just the original
accepted arithmetic counterexample and the single unadorned trial.
No coverage or selection premise is hidden in that characterization. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {τ : Fin 3 → M} {u k : M}

theorem Host.noRecognized (h : Host τ) (first : Special.Instance (τ 2) (τ 1) u) :
    ¬ Special.Instance (num A.sigmaBlock.code) (pair k (num 0)) u :=
  fun fixed => Host.noTruth τ h (recognizedAt τ (Host.test τ h) first fixed)

theorem Host.noCoincidence (h : Host τ) : ¬ sat τ Special.coincidence :=
  fun yes => Host.noTruth τ h (coincidenceAt τ (Host.test τ h) yes)

theorem noInterpreted : Proof (Time.localCtx r.plan) (.neg (I.Lines.interpreted truth)) := by
  apply I.consequence
  intro N _ _ ρ ctx good
  exact soundCtx noTruthPA ρ ctx (soundCtx readLocalPA ρ (ctx.cons good))

theorem high_iff_negative :
    FixedHigh ↔ ∀ (N : Type) [Ops N] [IsPA N] (τ : Fin 3 → N),
      sat τ I.datum.accepted → Test τ → ¬ sat τ I.datum.truth →
      ¬ Contains (τ 0) .union → ¬ Contains (τ 0) .power →
      ∀ m c i v, Checked (single m c) c → Drops (τ 0) i (row c (one 0 (one 8 m)) v) →
        Smaller (τ 0) (single m c) := by
  rw [high_iff_remaining]
  constructor
  · exact fun h N _ _ ρ a t n => h N ρ ((exactHost ρ).mpr ⟨a,t,n⟩)
  · exact fun h N _ _ ρ host => h N ρ host.1 (Host.test ρ host) (Host.noTruth ρ host)

#print axioms Host.noRecognized
#print axioms noInterpreted
#print axioms high_iff_negative
end LTF.TOP3.High
