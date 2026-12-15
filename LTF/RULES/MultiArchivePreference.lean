import LTF.RULES.MultiArchive
import LTF.RULES.FinitePreference

/-! Internal finite preference for one archive of source pairs.
Priority is the proved degree of the source formula; the secondary
coordinate is the actual pair of source code and assignment. The
pairing function itself is not assumed to order degrees lexically. -/
namespace LTF.RULES.MultiArchivePreference
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {archive out c e r cut index : M}

def Observes (archive index : M) :=
  ∃ r c e, index = pair r (pair c e) ∧
    WF c ∧ Degree c r ∧ mark archive c e

theorem defined : Definable₂ (Observes (M := M)) := by
  unfold Definable₂ Observes
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem atRow :
    Observes archive (pair r index) ↔
      ∃ c e, index = pair c e ∧ WF c ∧ Degree c r ∧ mark archive c e := by
  constructor
  · rintro ⟨q,c,e,equal,wf,degree,hit⟩
    obtain ⟨sameRank,samePoint⟩ := pair_inj equal
    subst q
    exact ⟨c,e,samePoint,wf,degree,hit⟩
  · rintro ⟨c,e,rfl,wf,degree,hit⟩
    exact ⟨r,c,e,rfl,wf,degree,hit⟩

theorem atPoint :
    Observes archive (pair r (pair c e)) ↔
      WF c ∧ Degree c r ∧ mark archive c e := by
  constructor
  · intro observation
    obtain ⟨d,f,equal,wf,degree,hit⟩ := atRow.mp observation
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    subst d f
    exact ⟨wf,degree,hit⟩
  · rintro ⟨wf,degree,hit⟩
    exact atRow.mpr ⟨c,e,rfl,wf,degree,hit⟩

theorem lower {d f s : M}
    (update : MultiArchive.Update archive r c e out)
    (root : Degree c r) (degree : Degree d s) (small : lt s r) :
    mark out d f ↔ mark archive d f := by
  have different : d ≠ c := by
    intro equal
    have same : s = r := KeyDegree.unique (equal ▸ degree) root
    exact lt_irrefl r (same ▸ small)
  constructor
  · intro hit
    rcases (update d f).mp hit with ⟨old,_⟩ | ⟨equal,_⟩
    · exact old
    · exact (different equal).elim
  · exact fun hit => (update d f).mpr (.inl ⟨hit,s,degree,.inl small⟩)

theorem choose (dp : Definable P) (inhabited : ∃ archive, P archive) (cut : M) :
    ∃ archive, FinitePreference.Ranked P Observes cut cut archive :=
  FinitePreference.maximizeRanked dp defined inhabited cut cut

/-- A real trim-and-insert repair keeps every lower-degree source
pair and all old pairs at the same degree. The new pair cannot be
missing from a maximal archive. No repair iteration is assumed. -/
theorem noUpdate
    (best : FinitePreference.Ranked P Observes cut cut archive)
    (candidate : P out) (update : MultiArchive.Update archive r c e out)
    (wf : WF c) (degree : Degree c r)
    (small : lt (pair c e) cut) (missing : ¬ mark archive c e) : False := by
  have rankSmall : lt r cut :=
    lt_trans (lt_of_le_of_lt (KeyDegree.nonincrease wf degree)
      (fst_lt_pair c e)) small
  have earlier : ∀ q point, lt q r → lt point cut →
      (Observes archive (pair q point) ↔ Observes out (pair q point)) := by
    intro q point lowQ _
    constructor
    · intro observation
      obtain ⟨d,f,eq,formed,measured,hit⟩ := atRow.mp observation
      exact atRow.mpr ⟨d,f,eq,formed,measured,
        (lower update degree measured lowQ).mpr hit⟩
    · intro observation
      obtain ⟨d,f,eq,formed,measured,hit⟩ := atRow.mp observation
      exact atRow.mpr ⟨d,f,eq,formed,measured,
        (lower update degree measured lowQ).mp hit⟩
  have keep : ∀ point, lt point cut →
      Observes archive (pair r point) → Observes out (pair r point) := by
    intro point _ observation
    obtain ⟨d,f,eq,formed,measured,hit⟩ := atRow.mp observation
    exact atRow.mpr ⟨d,f,eq,formed,measured,
      (update d f).mpr (.inl ⟨hit,r,measured,le_refl r⟩)⟩
  have agreement := FinitePreference.Ranked.monotoneRow defined
    best candidate rankSmall earlier keep
  have newMark : mark out c e := (update c e).mpr (.inr ⟨rfl,rfl⟩)
  have oldObservation := (agreement (pair c e) small).mpr
    (atPoint.mpr ⟨wf,degree,newMark⟩)
  exact missing (atPoint.mp oldObservation).2.2

#print axioms choose
#print axioms noUpdate
end LTF.RULES.MultiArchivePreference
