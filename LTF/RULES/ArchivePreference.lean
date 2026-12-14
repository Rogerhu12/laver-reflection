import LTF.RULES.KeyArchive
import LTF.RULES.RankPreference

/-! Applying internal degree preference to actual finite archives.
The candidate object is a pair of archive and table. Its observations
are archive membership, so rebuilding the table may change arbitrarily
many higher-degree table bits without affecting this argument. -/
namespace LTF.RULES.ArchivePreference
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {archive out t u c d r s cut : M}

def At (object code : M) := ∃ archive table, object = pair archive table ∧ bit archive code

theorem defined : Definable₂ (At (M := M)) := by
  unfold Definable₂ At
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem atPair : At (pair archive t) c ↔ bit archive c := by
  constructor
  · rintro ⟨other,table,equal,hit⟩
    obtain ⟨sameArchive,sameTable⟩ := pair_inj equal
    subst other table
    exact hit
  · exact fun hit => ⟨archive,t,rfl,hit⟩

theorem lower (update : KeyArchive.Update archive r c out)
    (root : KeyDegree.Degree c r) (degree : KeyDegree.Degree d s) (small : lt s r) :
    bit out d ↔ bit archive d := by
  have different : d ≠ c := by
    intro equal
    have same : s = r := KeyDegree.unique (equal ▸ degree) root
    exact lt_irrefl r (same ▸ small)
  constructor
  · intro hit
    rcases (update d).mp hit with ⟨old,_⟩ | equal
    · exact old
    · exact (different equal).elim
  · exact fun hit => (update d).mpr (.inl ⟨hit,s,degree,.inl small⟩)

theorem choose (dp : Definable P) (inhabited : ∃ z, P z) (cut : M) :
    ∃ z, FinitePreference.Ranked P (RankPreference.ByDegree At) cut cut z :=
  RankPreference.maximize dp defined inhabited cut cut

/-- The source-degree bound follows from the proved nonincrease
theorem. There is no assumption relating raw formula numbers to
structural degrees. Candidate membership must be supplied by the
actual archive repair construction. -/
theorem noUpdate
    (best : FinitePreference.Ranked P (RankPreference.ByDegree At)
      cut cut (pair archive t))
    (candidate : P (pair out u))
    (update : KeyArchive.Update archive r c out)
    (wf : WF c) (degree : KeyDegree.Degree c r)
    (small : lt c cut) (missing : ¬ bit archive c) : False := by
  apply RankPreference.noRepair defined best candidate wf degree
    (lt_of_le_of_lt (KeyDegree.nonincrease wf degree) small) small
  · intro d s _ measured below _
    constructor
    · intro hit
      exact atPair.mpr ((lower update degree measured below).mpr (atPair.mp hit))
    · intro hit
      exact atPair.mpr ((lower update degree measured below).mp (atPair.mp hit))
  · intro d _ measured _ hit
    exact atPair.mpr ((update d).mpr
      (.inl ⟨atPair.mp hit,r,measured,le_refl r⟩))
  · exact fun hit => missing (atPair.mp hit)
  · exact atPair.mpr ((update c).mpr (.inr rfl))

/-- The pure archive candidate needs no auxiliary table coordinate. -/
theorem bitDefined : Definable₂ (bit (M := M)) := by
  unfold Definable₂
  exact dp_bit (dt_var 0) (dt_var 1)

theorem chooseRaw (dp : Definable P) (inhabited : ∃ archive, P archive) (cut : M) :
    ∃ archive, FinitePreference.Ranked P (RankPreference.ByDegree bit) cut cut archive :=
  RankPreference.maximize dp bitDefined inhabited cut cut

theorem noUpdateRaw
    (best : FinitePreference.Ranked P (RankPreference.ByDegree bit) cut cut archive)
    (candidate : P out) (update : KeyArchive.Update archive r c out)
    (wf : WF c) (degree : KeyDegree.Degree c r)
    (small : lt c cut) (missing : ¬ bit archive c) : False := by
  apply RankPreference.noRepair bitDefined best candidate wf degree
    (lt_of_le_of_lt (KeyDegree.nonincrease wf degree) small) small
  · intro d s _ measured below _
    exact (lower update degree measured below).symm
  · intro d _ measured _ hit
    exact (update d).mpr (.inl ⟨hit,r,measured,le_refl r⟩)
  · exact missing
  · exact (update c).mpr (.inr rfl)

#print axioms choose
#print axioms chooseRaw
#print axioms noUpdateRaw
#print axioms noUpdate
end LTF.RULES.ArchivePreference
