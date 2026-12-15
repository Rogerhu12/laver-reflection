import LTF.H6.SubstLogic
import LTF.H6.FreeUpdate
import LTF.H6.FreeAtoms

/-!
# The assignment relation for a genuine substitution

The body before substitution is read at an updated assignment, and
its substituted code is read at the original assignment.  This
relation compares the values of the relevant names; it does not
identify the two independently normalized syntax codes.
-/
namespace LTF.RULES.SubstitutionEnv
open Laver.Arith LTF.A.Model
open LTF.H6
open Diagonal (Lookup atom)
open Assignment (Change Admissible)
open Choice (Choices chart)
variable {M : Type} [Ops M] [IsPA M]
variable {x y e v i j k l z a c : M}
variable {D : M → Prop} {W : Choices M} {n : Nat}

/-- `v` is the assignment for the original body; `e` is the
assignment for the code obtained by replacing `x` by `y`. -/
def Replaces (x y e v : M) :=
  ∃ z, Lookup e y z ∧ Change e x z v

theorem away (h : Change e i a v) (different : j ≠ i) :
    Lookup v j z ↔ Lookup e j z := by
  obtain ⟨w,hw⟩ := Diagonal.existsLookup e j
  have hv := h.2 j different w hw
  exact ⟨fun hz => Diagonal.unique hv hz ▸ hw,h.2 j different z⟩

theorem index (h : Replaces x y e v)
    (r : Replacement.changeIndex x y i j) :
    ∀ z, Lookup v i z ↔ Lookup e j z := by
  obtain ⟨a,ha,change⟩ := h
  rcases r with ⟨rfl,rfl⟩ | ⟨different,rfl⟩
  · intro z
    exact ⟨fun hz => Diagonal.unique change.1 hz ▸ ha,
      fun hz => Diagonal.unique ha hz ▸ change.1⟩
  · exact fun _ => away change different

theorem admissible (h : Replaces x y e v) (he : Admissible D e) :
    Admissible D v := by
  obtain ⟨z,hz,change⟩ := h
  exact Assignment.preserves he (he y z hz) change

theorem reflexive (e x : M) : Replaces x x e e := by
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e x
  exact ⟨z,hz,hz,fun _ _ _ h => h⟩

/-- The two updates commute when their binder is different from
both names involved in substitution. -/
theorem below {e' v' : M} (h : Replaces x y e v)
    (hx : x ≠ i) (hy : y ≠ i)
    (left : Change v i z v') (right : Change e i z e') :
    Replaces x y e' v' := by
  obtain ⟨a,ha,change⟩ := h
  refine ⟨a,right.2 y hy a ha,left.2 x hx a change.1,?_⟩
  intro j different w hw
  by_cases atBinder : j = i
  · subst j
    exact Diagonal.unique right.1 hw ▸ left.1
  · exact left.2 j atBinder w
      (change.2 j different w ((away right atBinder).mp hw))

/-- A binder at the replaced variable shadows the difference between
the assignments.  Their resulting codes can differ, but every lookup
agrees. -/
theorem shadow {e' v' : M} (h : Change e x a v)
    (left : Change v x z v') (right : Change e x z e') :
    Copy.Same v' e' := by
  intro j w
  by_cases atBinder : j = x
  · subst j
    exact ⟨fun hw => Diagonal.unique left.1 hw ▸ right.1,
      fun hw => Diagonal.unique right.1 hw ▸ left.1⟩
  · exact (away left atBinder).trans
      ((away h atBinder).trans (away right atBinder).symm)

/-- The same valuation cannot carry opposite global signs at two
different finite-support spellings.  This uses the actual selector
and does not assume a formation certificate. -/
theorem opposite (same : Copy.Same e v)
    (positive : Free.Positive D (chart Tower.selector) c e)
    (negative : Free.Negative D (chart Tower.selector) c v) : False := by
  rcases lt_trichotomy e v with h | h | h
  · have moved : Free.Positive D (chart Tower.selector) c v :=
      Free.enlarge (P := True) (.inl h) (fun i z => (same i z).symm) positive
    exact Free.exclude moved negative
  · subst v
    exact Free.exclude positive negative
  · have moved : Free.Negative D (chart Tower.selector) c e :=
      Free.enlarge (P := False) (.inl h) same negative
    exact Free.exclude positive moved

/-- Independent least-name normalizations preserve the related
values even when their chosen indices are different. -/
theorem normalizedIndex {u w r s : M} (h : Replaces x y e v)
    (rename : Replacement.changeIndex x y i j)
    (left : Aliases.First u v i r) (right : Aliases.First w e j s) :
    ∀ z, Lookup v r z ↔ Lookup e s z := by
  obtain ⟨a,ha⟩ := Diagonal.existsLookup v i
  have hv := Aliases.value left ha
  have he := Aliases.value right ((index h rename a).mp ha)
  intro z
  exact ⟨fun hz => Diagonal.unique hv hz ▸ he,
    fun hz => Diagonal.unique he hz ▸ hv⟩

theorem equalityOfReads
    (left : ∀ z, Lookup v i z ↔ Lookup e k z)
    (right : ∀ z, Lookup v j z ↔ Lookup e l z) :
    (Free.Positive D W (atom 0 i j) v ↔ Free.Positive D W (atom 0 k l) e) ∧
    (Free.Negative D W (atom 0 i j) v ↔ Free.Negative D W (atom 0 k l) e) := by
  obtain ⟨a,ha⟩ := Diagonal.existsLookup v i
  obtain ⟨b,hb⟩ := Diagonal.existsLookup v j
  have source := Free.equality (D := D) (W := W) ha hb
  have target := Free.equality (D := D) (W := W) ((left a).mp ha) ((right b).mp hb)
  exact ⟨source.1.trans target.1.symm,source.2.trans target.2.symm⟩

theorem membershipOfReads
    (left : ∀ z, Lookup v i z ↔ Lookup e k z)
    (right : ∀ z, Lookup v j z ↔ Lookup e l z) :
    (Free.Positive D W (atom 1 i j) v ↔ Free.Positive D W (atom 1 k l) e) ∧
    (Free.Negative D W (atom 1 i j) v ↔ Free.Negative D W (atom 1 k l) e) := by
  obtain ⟨a,ha⟩ := Diagonal.existsLookup v i
  obtain ⟨b,hb⟩ := Diagonal.existsLookup v j
  have source := Free.membership (D := D) (W := W) ha hb
  have target := Free.membership (D := D) (W := W) ((left a).mp ha) ((right b).mp hb)
  exact ⟨source.1.trans target.1.symm,source.2.trans target.2.symm⟩

theorem equality (h : Replaces x y e v)
    (left : Replacement.changeIndex x y i k)
    (right : Replacement.changeIndex x y j l) :
    (Free.Positive D W (atom 0 i j) v ↔ Free.Positive D W (atom 0 k l) e) ∧
    (Free.Negative D W (atom 0 i j) v ↔ Free.Negative D W (atom 0 k l) e) :=
  equalityOfReads (index h left) (index h right)

theorem membership (h : Replaces x y e v)
    (left : Replacement.changeIndex x y i k)
    (right : Replacement.changeIndex x y j l) :
    (Free.Positive D W (atom 1 i j) v ↔ Free.Positive D W (atom 1 k l) e) ∧
    (Free.Negative D W (atom 1 i j) v ↔ Free.Negative D W (atom 1 k l) e) :=
  membershipOfReads (index h left) (index h right)

def replacesF (x y e v : Term n) : Form n :=
  .ex (.and (Choice.lookupF e.lift y.lift (.var 0))
    (Choice.changeF e.lift x.lift (.var 0) v.lift))

theorem sat_replaces (ρ : Fin n → M) (x y e v : Term n) :
    sat ρ (replacesF x y e v) ↔
      Replaces (val ρ x) (val ρ y) (val ρ e) (val ρ v) := by
  simp only [replacesF,sat_ex,sat_and,Choice.sat_lookup,Choice.sat_change,val_lift]
  <;> rfl

#print axioms below
#print axioms shadow
#print axioms opposite
#print axioms normalizedIndex
#print axioms equality
#print axioms membership
#print axioms sat_replaces
end LTF.RULES.SubstitutionEnv
