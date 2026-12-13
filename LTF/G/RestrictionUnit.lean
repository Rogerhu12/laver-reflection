import LTF.G.RestrictionRow
import LTF.E.Make
import LTF.G.CodedUnit

/-! Both applications use E's actual query. Only the unrestricted
version needs an open PA derivation of a usable bottom input time. -/
namespace LTF.G.Restriction
open Laver.Arith
open LTF.E.Coded (restriction)
open LTF.I.Lines (Reading)

/-- Standard interpretation of the timing side condition. No statement
about standard valuations is used in the PA argument. -/
theorem window_eval {d : E.Coded.Data Nat} {len p : Nat} {u : Fin 6 → Nat}
    (t : E.Coded.Input d len p u) (ρ : Env 8)
    (r : ρ 3 = d.trialCode) (l : ρ 4 + 1 = len) :
    available.eval ρ ↔ max 165 (ρ 0 + 164) + 158 ≤ len := by
  rw [available, Form.eval_ex]
  have ok (k : Nat) : permitted.eval (push k ρ) ↔
      ρ 0 + 164 ≤ k ∧ 165 ≤ k ∧ k + 158 ≤ len := by
    rw [permitted, Form.eval_and, atBottom, Form.eval_inst, Form.eval_inst]
    change ((¬ k < (UnitPA.Coded.start.lift.eval (push k ρ))) ∧
      restriction.scope.eval (push 0 (push 0 (push k ρ)))) ↔ _
    rw [Term.eval_lift, t.scope ρ r l]
    change ((¬ k < ρ 0 + 2 + 162) ∧ _) ↔ _
    constructor
    · rintro ⟨h,a,b,_⟩
      exact ⟨by omega,a,b⟩
    · rintro ⟨h,a,b⟩
      exact ⟨by omega,a,b,.bot,.bot,rfl,rfl,trivial,trivial,.inr trivial,trivial⟩
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨a,b,c⟩ := (ok k).mp h
    omega
  · intro h
    exact ⟨_,(ok (max 165 (ρ 0 + 164))).mpr ⟨by omega,by omega,h⟩⟩

variable (r : Reading) (lower upper : Form 9) (sim outside : Form 10)

theorem selected_unit (domain : restriction.Domain r.selected) :
    (levels lower upper sim outside).Unit (r.qualified restriction) :=
  unit domain lower upper sim outside

theorem selected_record (domain : restriction.Domain r.selected) :
    Proof (r.qualified restriction) (certificate (levels lower upper sim outside)) :=
  same_record domain lower upper sim outside

theorem active_row (domain : restriction.Domain r.selected) :
    Proof (r.qualified restriction)
      (.and I.Trial.atTriple.lift.lift.lift
        (.and (certificate (levels lower upper sim outside))
          (.all (.imp restriction.record (rowEq (levels lower upper sim outside)))))) := by
  have h := selected_record r lower upper sim outside domain
  exact .pair ((UnitPA.Coded.selected_trial r).more _) (.pair h (every_record h))

theorem selected_full (domain : restriction.Domain r.selected) (live : Proof r.selected available) :
    (fullLevels lower upper sim outside).Unit (r.qualified restriction) :=
  full_unit domain lower upper sim outside live

private theorem applyTop (a : I.Levels)
    (domain : restriction.Domain r.selected) (forward : restriction.Forward r.selected)
    (reverse : restriction.Reverse r.selected) (row : a.Unit (r.qualified restriction))
    (trim : a.Trim (r.qualified restriction))
    (wf : a.WellFounded (r.qualified restriction))
    (inc : a.Inclusion (r.qualified restriction))
    (inv : a.Invariant (r.qualified restriction)) (finish : r.Top restriction a) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord restriction a (E.Coded.make r) (E.Coded.time _) domain
    (E.Coded.decision _) forward reverse row trim wf inc inv finish

theorem top
    (domain : restriction.Domain r.selected) (forward : restriction.Forward r.selected)
    (reverse : restriction.Reverse r.selected)
    (trim : (levels lower upper sim outside).Trim (r.qualified restriction))
    (wf : (levels lower upper sim outside).WellFounded (r.qualified restriction))
    (inc : (levels lower upper sim outside).Inclusion (r.qualified restriction))
    (inv : (levels lower upper sim outside).Invariant (r.qualified restriction))
    (finish : r.Top restriction (levels lower upper sim outside)) :
    Proof r.selected (r.level.inst Reading.height) :=
  applyTop r _ domain forward reverse (selected_unit r lower upper sim outside domain)
    trim wf inc inv finish

theorem full_top
    (domain : restriction.Domain r.selected) (forward : restriction.Forward r.selected)
    (reverse : restriction.Reverse r.selected) (live : Proof r.selected available)
    (trim : (fullLevels lower upper sim outside).Trim (r.qualified restriction))
    (wf : (fullLevels lower upper sim outside).WellFounded (r.qualified restriction))
    (inc : (fullLevels lower upper sim outside).Inclusion (r.qualified restriction))
    (inv : (fullLevels lower upper sim outside).Invariant (r.qualified restriction))
    (finish : r.Top restriction (fullLevels lower upper sim outside)) :
    Proof r.selected (r.level.inst Reading.height) :=
  applyTop r _ domain forward reverse (selected_full r lower upper sim outside domain live)
    trim wf inc inv finish

#check selected_unit
#check selected_record
#check active_row
#check selected_full
#check top
#check full_top
#print axioms window_eval
#print axioms selected_unit
#print axioms selected_record
#print axioms active_row
#print axioms selected_full
#print axioms top
#print axioms full_top
end LTF.G.Restriction
