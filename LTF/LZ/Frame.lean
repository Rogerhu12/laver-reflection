import LTF.LZ.Horn

/-! Logical steps in the PA frame, independent of the chosen reading. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.I.Lines
open LTF.F.Internal (skip)

set_option maxRecDepth 4096

theorem checkedAt (s : Reading) : Proof (frame s) checked :=
  trace s (scan s) (horn s)

theorem current {r : Reading} (h : r.ZF) : Proof (frame r) (skip r.truth) := by
  unfold Reading.ZF at h
  have hv : Proof ((table r.truth).zf :: r.context) (valid r.truth) :=
    (h.more _).mp (.here _ _)
  unfold valid at hv
  have hx : Proof (suffix :: (table r.truth).zf :: r.context)
      (.all (.imp (B.prfAt (.var 1) (.var 0)) (skip r.truth))) :=
    (hv.more _).mp (.here _ _)
  unfold frame prior
  exact (hx.fresh.more _).mp (.here _ _)


theorem carry {n : Nat} {Γ : Context n} {p : Form n} (t l : Form (n+1))
    (yes : Proof Γ p) : Proof (l :: t :: raiseCtx Γ) p.lift := by
  apply I.consequence
  intro M _ _ σ ctx
  let ρ : Fin n → M := fun i => σ i.succ
  have η : ext (σ 0) ρ = σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have rest : SatCtx σ (raiseCtx Γ) := fun _ hm => ctx _ (.tail _ (.tail _ hm))
  rw [← η] at rest ⊢
  exact (sat_lift ..).mpr (soundCtx yes ρ ((raise_iff _).mp rest))

theorem against {n : Nat} {Γ : Context n} {t l y : Form (n+1)}
    (bad : Proof (l :: t :: raiseCtx Γ) (.neg y)) :
    Proof (l :: t :: raiseCtx Γ) y ↔ Proof Γ (.neg (.ex (.and t l))) := by
  constructor
  · intro pos
    apply I.consequence
    intro M _ _ σ ctx hit
    obtain ⟨o,ho⟩ := (sat_ex ..).mp hit
    obtain ⟨hs,hl⟩ := (sat_and ..).mp ho
    have full := (((raise_iff o).mpr ctx).cons hs).cons hl
    exact soundCtx bad _ full (soundCtx pos _ full)
  · intro none
    apply I.consequence
    intro M _ _ σ ctx
    let ρ : Fin n → M := fun i => σ i.succ
    have η : ext (σ 0) ρ = σ := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have rest : SatCtx σ (raiseCtx Γ) := fun _ hm => ctx _ (.tail _ (.tail _ hm))
    have lift : SatCtx (ext (σ 0) ρ) (raiseCtx Γ) := by rw [η]; exact rest
    have g : SatCtx ρ Γ := (raise_iff (σ 0)).mp lift
    apply False.elim
    apply soundCtx none ρ g
    apply (sat_ex ..).mpr
    refine ⟨σ 0,?_⟩
    rw [η,sat_and]
    exact ⟨ctx _ (.tail _ (.head _)),ctx _ (.head _)⟩

#print axioms current
#print axioms checkedAt
end LTF.LZ
