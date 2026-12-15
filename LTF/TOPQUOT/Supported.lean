import LTF.DESCENT.TrialRaw
import LTF.TOPQUOT.Front

/-! Extract the raw inputs of the two projections from one trial.
The construction also works with stronger simultaneous obligations:
the table need not be chosen again. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

variable {V : M → Prop} (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)

theorem rawKit {D : Table M} (h : Trial.RawLaws D.raw)
    (asymm : ∀ x y, D.R x y → ¬ D.R y x) : Nonempty (Kit D.raw) := by
  obtain ⟨z,hz⟩ := h.empty
  exact ⟨⟨h.slices,h.rows,D.asymm asymm,h.power,h.collect,z,hz⟩⟩

theorem makeKit (src : ∀ q z, Trial.Source q z → ∀ e, V (pair q e))
    (asymm : ∀ x y, Trial.R V x y → ¬ Trial.R V y x)
    (extra : ∀ f ∈ Trial.support, ∀ e, V (pair (num f.code) e)) :
    Nonempty (Kit (ofTrial d t a).raw) :=
  rawKit (Trial.rawLaws (ofTrial d t a).raw (ofTrial d t a).transfer src extra) asymm

theorem fromFailure (ρ : Fin 8 → M)
    (bad : SatCtx (TOP2.Branch.base ρ) I.Schedule.bad) :
    ∃ (V : M → Prop) (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
      (L : Kit (ofTrial d t a).raw), Ambient L.world ∧ PowerRows L.world.mem ∧
      ∀ q e, WF q → (L.world.holds q e ↔
        V (pair (mergeLanguage.code (Well.language.code q)) e)) := by
  obtain ⟨F,df,tf,af,src,asymm,extra⟩ := Trial.supported ρ bad
  obtain ⟨L⟩ := makeKit df tf af src asymm extra
  refine ⟨F,df,tf,af,L,L.ambient,L.powerRows,?_⟩
  intro q e wf
  exact (L.holds wf e).trans
    ((ofTrial df tf af).transfer (mergeLanguage.formed (Well.language.formed wf)) e)

#print axioms makeKit
#print axioms fromFailure
end LTF.TOPQUOT
