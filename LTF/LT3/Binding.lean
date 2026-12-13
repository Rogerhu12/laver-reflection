import LTF.LT3.Select
import LTF.LT3.Height

namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.L1
open LaverReflection (slot)

set_option maxRecDepth 4096

private theorem denyInst (Γ : Context 8) (p : Form 9) (t : Term 8)
    (deny : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M),
      SatCtx ρ Γ → ¬ sat (ext (val ρ t) ρ) p) : Proof Γ (.neg (p.inst t)) := by
  apply I.consequence
  intro M _ _ ρ ctx h
  exact deny M ρ ctx ((sat_inst ρ t p).mp h)

private theorem atTop {M : Type} [Ops M] (ρ : Fin 8 → M) (H c : M)
    (pos : H ≠ num 0) (active : sat ρ I.Lines.active.lift)
    (hc : sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE)
    (lvl : sat (ext H ρ) Endpoint.Signs.level) :
    sat (ext c (ext H ρ)) (Endpoint.Signs.higher (slot 8) (slot 9) 10) := by
  rw [Endpoint.Signs.level,sat_and] at lvl
  have above : sat (ext H ρ) Endpoint.Signs.above := lvl.2 pos
  have suffix : sat (ext H ρ) I.Lines.suffix.lift.lift := by
    rw [sat_lift]
    rw [Form.lift,sat_sub,I.Lines.active,sat_and] at active
    rw [Form.lift,sat_sub]
    exact active.1
  have checked : sat (ext c (ext H ρ)) (B.prfAt (.var 3) (.var 0)) := by
    rw [I.Lines.prf]
    exact hc
  exact above suffix c checked

/-- The output picked at j=0 has to be read at j=m+3. -/
theorem noHigh (align : Proof (Back.current r) Back.equation) :
    Proof r.selected (.neg (r.level.inst Reading.height)) := by
  apply denyInst
  intro M _ _ ρ ctx step
  let H := add (ρ 0) (num 3)
  have gap : lt (add (ρ 0) (num 2)) H := by
    unfold H
    rw [numeral 2, add_succ]
    exact lt_succ_self _
  have pos := lt_of_le_of_lt (zero_le _) gap
  have ne : H ≠ num 0 := by
    intro e
    rw [e] at pos
    exact lt_irrefl _ pos
  obtain ⟨c,d,hd,hc⟩ := selectCode align ρ ctx pos
  have read := atTop ρ H c ne (ctx _ (.tail _ (.head _))) hc step
  let σ := ext c (ext H ρ)
  exact Mask.noHolds σ d hd (highReading σ gap read)

private theorem iffBad {Γ : Context 8} {p : Form 8} (deny : Proof Γ (.neg p)) :
    Proof Γ p ↔ Proof Γ (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · intro t
    exact Proof.negI (q := p) (t.more _) (deny.more _)
  · intro h
    exact Proof.reductio (q := .eq (.num 0) (.num 0)) (.refl _) (h.more _)

theorem topIff (align : Proof (Back.current r) Back.equation) :
    r.Top q a ↔ Proof (a.represented :: r.qualified q) (.neg (.eq (.num 0) (.num 0))) :=
  iffBad (((noHigh align).more q.law).more a.represented)

end LTF.LT3
