import LTF.LT3.Select
import LTF.LT3.Height

namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.L1
open LaverReflection (slot)

set_option maxRecDepth 4096

/-- Decompose the level while both the bottom predicate and
the higher reading are variables. This avoids expanding any world. -/
private def layers (lo : Form 9) (hi : Form 10) : Form 9 :=
  .and (.imp (.eq (.var 0) (.num 0)) lo)
    (.imp (.neg (.eq (.var 0) (.num 0))) (.imp I.Lines.suffix.lift.lift
      (.all (.imp (B.prfAt (.var 3) (.var 0)) hi))))

private theorem atLayer (lo : Form 9) (hi : Form 10)
    {M : Type} [Ops M] (ρ : Fin 8 → M) (H c : M)
    (pos : H ≠ num 0) (active : sat ρ I.Lines.active.lift)
    (hc : sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE)
    (lvl : sat (ext H ρ) (layers lo hi)) : sat (ext c (ext H ρ)) hi := by
  rw [layers,sat_and] at lvl
  have suffix : sat (ext H ρ) I.Lines.suffix.lift.lift := by
    rw [sat_lift]
    rw [Form.lift,sat_sub,I.Lines.active,sat_and] at active
    rw [Form.lift,sat_sub]
    exact active.1
  have checked : sat (ext c (ext H ρ)) (B.prfAt (.var 3) (.var 0)) := by
    rw [I.Lines.prf]
    exact hc
  exact lvl.2 pos suffix c checked

theorem atTop {M : Type} [Ops M] (ρ : Fin 8 → M) (H c : M)
    (pos : H ≠ num 0) (active : sat ρ I.Lines.active.lift)
    (hc : sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE)
    (lvl : sat (ext H ρ) Endpoint.Signs.level) :
    sat (ext c (ext H ρ)) (Endpoint.Signs.higher (slot 8) (slot 9) 10) :=
  atLayer (I.Lines.valid Endpoint.Signs.truth).lift.lift
    (Endpoint.Signs.higher (slot 8) (slot 9) 10) ρ H c pos active hc lvl

end LTF.LT3
