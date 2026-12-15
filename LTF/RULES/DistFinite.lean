import LTF.RULES.DistConstraints
import LTF.H6.FreeReadback
import LTF.B.Sound

/-!
# Nonvacuous completion after a larger source challenge

For a fixed external set formula C that is true in the actual name
structure, all its relevant leaves stabilize at some challenge.  Every
later original mask then has a completion making C true.  This also
preserves an arbitrary internal query q that was already Positive.

The constraint C is external B.Fm syntax.  The query q, the assignment,
the source challenge and the ambient PA model are unrestricted.  This
is the finite-constraint step; it does not internalize a family of
nonstandard raw logical instances.
-/
namespace LTF.RULES.DistFinite
open LTF.A.Model LTF.H6
open Tower (names selector)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M] {h e q : M}

abbrev Compatible (p s q e c t : M) := DistConstraints.Compatible p s q e c t

/-- The existing soundness theorem supplies the internal nonfalsity
criterion, rather than assuming completion or readback as a premise. -/
theorem completeLater (c : B.Fm) (θ : Nat → Obj h)
    (matching : Readback.Matches e θ) (trueC : B.Fm.Holds rel θ c) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names h) (chart selector) b p s →
      ∃ t, Compatible p s q e (num c.code) t :=
  DistConstraints.completeLater (fun no => (Free.Sound.soundBoth c matching).2 no trueC)

/-- The same original forcing certificate survives the extra constraint,
and a compatible completion is explicitly supplied at every challenge. -/
theorem preserve (c : B.Fm) (θ : Nat → Obj h)
    (matching : Readback.Matches e θ) (trueC : B.Fm.Holds rel θ c)
    (positive : Free.Positive (names h) (chart selector) q e) :
    ∀ b, ∃ p s, Free.Mask (names h) (chart selector) b p s ∧
      (∃ t, Compatible p s q e (num c.code) t) ∧
      ∀ t, Compatible p s q e (num c.code) t → bit t q :=
  DistConstraints.preserve
    (fun no => (Free.Sound.soundBoth c matching).2 no trueC) positive

/-- Every admissible coded assignment has the required external reading. -/
theorem preserveValid (c : B.Fm) (valid : B.Valid (rel (h := h)) c)
    (admissible : Assignment.Admissible (names h) e)
    (positive : Free.Positive (names h) (chart selector) q e) :
    ∀ b, ∃ p s, Free.Mask (names h) (chart selector) b p s ∧
      (∃ t, Compatible p s q e (num c.code) t) ∧
      ∀ t, Compatible p s q e (num c.code) t → bit t q := by
  let value (i : Nat) : M := Classical.choose (Diagonal.existsLookup e (num i))
  have chosen (i : Nat) : Diagonal.Lookup e (num i) (value i) :=
    Classical.choose_spec (Diagonal.existsLookup e (num i))
  let θ (i : Nat) : Obj h := ⟨value i,admissible _ _ (chosen i)⟩
  exact preserve c θ (fun i => chosen i) (valid θ) positive

def distribution (i : Nat) (a b : B.Fm) : B.Fm :=
  .imp (.all i (.imp a b)) (.imp a (.all i b))

/-- This is ordinary first-order validity in the actual name structure;
no set-theory model assumption is involved. -/
theorem distributionTrue (i : Nat) (a b : B.Fm) (fresh : a.free i = false) :
    B.Valid (rel (h := h)) (distribution i a b) := by
  intro θ all yes z
  apply all z
  apply (B.Fm.holds_congr a (s := θ) (t := B.Fm.setAt θ i z) ?_).mp yes
  intro j seen
  have different : j ≠ i := by
    intro eq
    subst j
    have impossible : false = true := fresh.symm.trans seen
    cases impossible
  simp only [B.Fm.setAt,if_neg different]

/-- A real distribution constraint admits the source-bound repair for
every query already recognized by the original interpretation. -/
theorem distributionPreserves (i : Nat) (a b : B.Fm) (fresh : a.free i = false)
    (admissible : Assignment.Admissible (names h) e)
    (positive : Free.Positive (names h) (chart selector) q e) :
    ∀ challenge, ∃ p s,
      Free.Mask (names h) (chart selector) challenge p s ∧
      (∃ t, Compatible p s q e (num (distribution i a b).code) t) ∧
      ∀ t, Compatible p s q e (num (distribution i a b).code) t → bit t q :=
  preserveValid _ (distributionTrue i a b fresh) admissible positive

#print axioms completeLater
#print axioms preserve
#print axioms preserveValid
#print axioms distributionTrue
#print axioms distributionPreserves
end LTF.RULES.DistFinite
