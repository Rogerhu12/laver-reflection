import LTF.RULES.FinitePreference
import LTF.RULES.KeyDegree

/-! Finite preference ordered by the actual structural degree graph.
Multiple codes at one degree may gain truth together. A repair cannot
improve a chosen candidate when all lower degrees are unchanged and
no truth at the same degree is lost. Candidate membership remains a
required concrete premise of this finite optimization theorem. -/
namespace LTF.RULES.RankPreference
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {V : M → M → Prop}
variable {t u c r cols rows : M}

def ByDegree (V : M → M → Prop) (t index : M) :=
  ∃ r c, index = pair r c ∧ WF c ∧ KeyDegree.Degree c r ∧ V t c

theorem defined (dv : Definable₂ V) :
    Definable₂ (ByDegree V) := by
  unfold Definable₂ ByDegree
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply app₂ dv
    | apply dt_pair
    | apply dt_var
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem atPair :
    ByDegree V t (pair r c) ↔ WF c ∧ KeyDegree.Degree c r ∧ V t c := by
  constructor
  · rintro ⟨q,d,equal,wf,degree,yes⟩
    obtain ⟨sameR,sameC⟩ := pair_inj equal
    subst q d
    exact ⟨wf,degree,yes⟩
  · rintro ⟨wf,degree,yes⟩
    exact ⟨r,c,rfl,wf,degree,yes⟩

theorem congruent
    (keep : WF c → KeyDegree.Degree c r → (V t c ↔ V u c)) :
    ByDegree V t (pair r c) ↔ ByDegree V u (pair r c) := by
  constructor
  · intro source
    obtain ⟨wf,degree,yes⟩ := atPair.mp source
    exact atPair.mpr ⟨wf,degree,(keep wf degree).mp yes⟩
  · intro source
    obtain ⟨wf,degree,yes⟩ := atPair.mp source
    exact atPair.mpr ⟨wf,degree,(keep wf degree).mpr yes⟩

theorem monotone
    (keep : WF c → KeyDegree.Degree c r → V t c → V u c) :
    ByDegree V t (pair r c) → ByDegree V u (pair r c) := by
  intro source
  obtain ⟨wf,degree,yes⟩ := atPair.mp source
  exact atPair.mpr ⟨wf,degree,keep wf degree yes⟩

theorem maximize (dp : Definable P) (dv : Definable₂ V)
    (inhabited : ∃ t, P t) (cols rows : M) :
    ∃ t, FinitePreference.Ranked P (ByDegree V) cols rows t :=
  FinitePreference.maximizeRanked dp (defined dv) inhabited cols rows

/-- A repair may add all aliases at the target degree simultaneously.
The theorem uses genuine internal finite maximization and does not
assume that repeated repair steps terminate. -/
theorem noRepair (dv : Definable₂ V)
    (best : FinitePreference.Ranked P (ByDegree V) cols rows t)
    (candidate : P u) (wf : WF c) (degree : KeyDegree.Degree c r)
    (rankSmall : lt r rows) (codeSmall : lt c cols)
    (earlier : ∀ a q, WF a → KeyDegree.Degree a q →
      lt q r → lt a cols → (V t a ↔ V u a))
    (keep : ∀ a, WF a → KeyDegree.Degree a r →
      lt a cols → V t a → V u a)
    (old : ¬ V t c) (new : V u c) : False := by
  have agreement := FinitePreference.Ranked.monotoneRow (defined dv)
    best candidate rankSmall
    (fun q a lowQ lowA => congruent (fun formed measured =>
      earlier a q formed measured lowQ lowA))
    (fun a lowA => monotone (fun formed measured =>
      keep a formed measured lowA))
  have source := (agreement c codeSmall).mpr (atPair.mpr ⟨wf,degree,new⟩)
  exact old (atPair.mp source).2.2

#print axioms maximize
#print axioms noRepair
end LTF.RULES.RankPreference
