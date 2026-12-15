import LTF.RULES.LiveExtract
import LTF.RULES.SelfExtension

/-!
# Persistent forcing with the self-instantiation constraints

The witness includes an explicit internal cutoff above the formula.
A larger cutoff restricts to the original one, so finite supports can
be combined for modus ponens. Nonempty completion is proved from the
actual selector and SelfSaturation, rather than assumed as a property
of the new compatibility relation.
-/
namespace LTF.RULES.SelfLogic
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open Stable (Live)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {p s u v h a c e cut k t : M} {P : Prop}

def Compatible (p s cut e t : M) :=
  Free.Compatible p s cut e t ∧ SelfExtension.Law cut t

def Forces (p s cut c e : M) (P : Prop) :=
  lt c cut ∧ ∀ t, Compatible p s cut e t → (bit t c ↔ P)

def Positive (h c e : M) :=
  ∃ p s cut, Live (names h) (chart selector) p s ∧ Forces p s cut c e True

def Negative (h c e : M) :=
  ∃ p s cut, Live (names h) (chart selector) p s ∧ Forces p s cut c e False

def Valid (h c : M) :=
  ∀ e, Assignment.Admissible (names h) e → Positive h c e

theorem Compatible.restrict (table : Compatible p s cut e t) (small : le k cut) :
    Compatible p s k e t :=
  ⟨table.1.restrict small,table.2.restrict small⟩

theorem Compatible.pull (table : Compatible u v cut e t) (keep : Free.Includes p s u v) :
    Compatible p s cut e t :=
  ⟨table.1.pull keep,table.2⟩

theorem Forces.mono (forced : Forces p s cut c e P) (keep : Free.Includes p s u v) :
    Forces u v cut c e P :=
  ⟨forced.1,fun t table => forced.2 t (table.pull keep)⟩

theorem Forces.enlarge (forced : Forces p s cut c e P) (small : le cut k) :
    Forces p s k c e P :=
  ⟨lt_of_lt_of_le forced.1 small,fun t table => forced.2 t (table.restrict small)⟩

/-- At every requested source challenge there is an actual mask
extension retaining every original mark, with a common completion
satisfying all self-instantiation constraints below the cutoff. -/
theorem extendAt (live : Live D (chart selector) p s)
    (admitted : Assignment.Admissible D e) (cut b : M) :
    ∃ u v, Free.Mask D (chart selector) b u v ∧ Free.Includes p s u v ∧
      ∃ t, Compatible u v cut e t := by
  obtain ⟨r,d,mask,old⟩ := live (Copy.budget e cut b)
  obtain ⟨u,v,new,keep,t,table,law⟩ :=
    SelfSaturation.allSelf (cut := cut) admitted mask
  exact ⟨u,v,new,⟨fun c f hit => keep.1 c f (old.1 c f hit),
    fun c f hit => keep.2 c f (old.2 c f hit)⟩,t,table,law⟩

theorem complete (live : Live D (chart selector) p s)
    (admitted : Assignment.Admissible D e) (cut : M) :
    ∃ t, Compatible p s cut e t := by
  obtain ⟨u,v,_,keep,t,table⟩ := extendAt live admitted cut (num 0)
  exact ⟨t,table.pull keep⟩

/-- Both signs of the original semantics embed through fixed
persistent supports. No admissibility assumption is needed here. -/
theorem ofOriginal (source : Free.Positive (names h) (chart selector) c e) :
    Positive h c e := by
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp source
  exact ⟨p,s,S c,live,lt_succ_self c,fun t table => forced t table.1⟩

theorem ofOriginalNegative (source : Free.Negative (names h) (chart selector) c e) :
    Negative h c e := by
  obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp source
  exact ⟨p,s,S c,live,lt_succ_self c,fun t table => forced t table.1⟩

theorem ofOriginalValid (source : Free.Valid (names h) (chart selector) c) :
    Valid h c :=
  fun e admitted => ofOriginal (source e admitted)

theorem mpAt (minor : Positive h a e) (major : Positive h (atom 3 a c) e) :
    Positive h c e := by
  obtain ⟨p,s,k,left,fp⟩ := minor
  obtain ⟨u,v,l,right,fg⟩ := major
  obtain ⟨r,d,live,keepLeft,keepRight⟩ := left.merge right
  let bound := S (add (add k l) (atom 3 a c))
  have leftBound : le k bound :=
    le_trans (le_trans (le_add_right k l) (le_add_right (add k l) (atom 3 a c)))
      (le_of_lt (lt_succ_self _))
  have rightBound : le l bound :=
    le_trans (le_trans (le_add_left k l) (le_add_right (add k l) (atom 3 a c)))
      (le_of_lt (lt_succ_self _))
  have formulaBound : lt (atom 3 a c) bound :=
    lt_of_le_of_lt (le_add_left (add k l) (atom 3 a c)) (lt_succ_self _)
  have premise := (fp.mono keepLeft).enlarge leftBound
  have implication := (fg.mono keepRight).enlarge rightBound
  refine ⟨r,d,bound,live,lt_trans (Choice.rightSmall 3 a c) formulaBound,?_⟩
  intro t table
  exact iff_true_intro ((table.1.imp formulaBound).mp
    ((implication.2 t table).mpr trivial) ((premise.2 t table).mpr trivial))

theorem mp (minor : Valid h a) (major : Valid h (atom 3 a c)) : Valid h c :=
  fun e admitted => mpAt (minor e admitted) (major e admitted)

/-- Actual completion excludes simultaneous positive and negative
forcing at every admissible assignment. -/
theorem exclude (admitted : Assignment.Admissible (names h) e)
    (yes : Positive h c e) (no : Negative h c e) : False := by
  obtain ⟨p,s,k,left,fp⟩ := yes
  obtain ⟨u,v,l,right,fn⟩ := no
  obtain ⟨r,d,live,keepLeft,keepRight⟩ := left.merge right
  obtain ⟨t,table⟩ := complete live admitted (add k l)
  have good := ((fp.mono keepLeft).enlarge (le_add_right k l)).2 t table
  have bad := ((fn.mono keepRight).enlarge (le_add_left k l)).2 t table
  exact bad.mp (good.mpr trivial)

/-- Every internal self-instantiation code is true, with the empty
persistent support. The explicit cutoff is above the whole axiom. -/
theorem selfInst (i a e : M) : Positive h (atom 3 (atom 4 i a) a) e := by
  let c := atom 3 (atom 4 i a) a
  refine ⟨num 0,num 0,S c,Live.empty,lt_succ_self c,?_⟩
  intro t table
  exact iff_true_intro ((table.1.imp (lt_succ_self c)).mpr
    (table.2 i a (lt_trans (Choice.leftSmall 3 (atom 4 i a) a) (lt_succ_self c))))

theorem selfInstValid (h i a : M) : Valid h (atom 3 (atom 4 i a) a) :=
  fun e _ => selfInst i a e

#print axioms extendAt
#print axioms complete
#print axioms ofOriginal
#print axioms ofOriginalNegative
#print axioms mpAt
#print axioms exclude
#print axioms selfInstValid
end LTF.RULES.SelfLogic
