import LTF.LT3.Level

namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.L1
open LaverReflection (slot)

set_option maxRecDepth 4096

private theorem denyAtHeight (Γ : Context 8) (p : Form 9)
    (deny : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M),
      SatCtx ρ Γ → ¬ sat (ext (add (ρ 0) (num 3)) ρ) p) :
    Proof Γ (.neg (p.inst Reading.height)) := by
  apply I.consequence
  intro M _ _ ρ ctx h
  exact deny M ρ ctx ((sat_inst ρ Reading.height p).mp h)

private theorem same : r.level = Endpoint.Signs.level := rfl

/-- The output picked at j=0 has to be read at j=m+3. -/
theorem noHigh (align : Proof (Back.current r) Back.equation) :
    Proof r.selected (.neg (r.level.inst Reading.height)) := by
  rw [same]
  refine denyAtHeight r.selected Endpoint.Signs.level ?_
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
  have active : sat ρ I.Lines.active.lift := ctx _ (.tail _ (.head _))
  have read := atTop ρ H c ne active hc step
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

#check noHigh
#print axioms noHigh
#print axioms topIff

end LTF.LT3
