import LTF.RULES.ArchiveCandidate

/-! A regression for one specific unsuccessful recursive repair.
If binder bodies quantify over global archive completions of the
whole current support, an impossible positive universal eliminates
every completion and thereby certifies its own body vacuously.
The strict degree slice removes that mark and all of its key aliases. -/
namespace LTF.RULES.RankTailFailure
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart negCode Next)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h root cut p s archive b c e f r u v : M}

def body : M := negCode (atom 0 (num 0) (num 0))
def head : M := atom 4 (num 1) body

theorem bodyWF : WF (body : M) :=
  RawTree.wfNegIntro (RawTree.wfEqIntro (num 0) (num 0))

theorem headWF : WF (head : M) := RawTree.wfAllIntro (num 1) bodyWF

/-- This is an actual family of archive models, not an assumed
nonempty completion relation. All support entries are read globally. -/
def Completion (h root cut p s archive : M) :=
  ArchiveCandidate.Candidate h root cut archive ∧
  ∀ c f, (mark p c f → KeyArchive.Read h root archive c f) ∧
    (mark s c f → ¬ KeyArchive.Read h root archive c f)

def Forces (h root cut p s c f : M) (P : Prop) :=
  ∀ archive, Completion h root cut p s archive →
    (KeyArchive.Read h root archive c f ↔ P)

def Binders (h root cut b p s c f : M) :=
  ∀ i a, c = atom 4 i a →
    (mark p c f → ∀ z, (lt z b ∨ chart selector i a f z) → names h z →
      ∃ g, Next f i z g ∧ Forces h root cut p s a g True) ∧
    (mark s c f → ∃ z, names h z ∧ chart selector i a f z ∧
      ∃ g, Next f i z g ∧ Forces h root cut p s a g False)

def Row (h root cut b p s c f : M) :=
  WF c ∧ Free.Leaf c ∧ Free.Atoms p s c f ∧ Binders h root cut b p s c f

def Mask (h root cut b p s : M) :=
  ∀ c f, mark p c f ∨ mark s c f → Row h root cut b p s c f

def Live (h root cut p s : M) :=
  ∀ b, ∃ u v, Mask h root cut b u v ∧ Free.Includes p s u v

theorem notBody (safe : KeyArchive.NoNegative h root archive)
    (admitted : Assignment.Admissible (names h) e) :
    ¬ KeyArchive.Read h root archive (body : M) e := by
  intro yes
  obtain ⟨z,lookup⟩ := Diagonal.existsLookup e (num 0)
  have equal := (KeyArchive.equality safe admitted lookup lookup).mpr rfl
  exact (KeyArchive.negation h root archive (atom 0 (num 0) (num 0)) e).mp yes equal

theorem notHead (candidate : ArchiveCandidate.Candidate h root cut archive)
    (admitted : Assignment.Admissible (names h) e) :
    ¬ KeyArchive.Read h root archive (head : M) e := by
  intro yes
  obtain ⟨z,lookup⟩ := Diagonal.existsLookup e (num 1)
  have unchanged : Assignment.Change e (num 1) z e :=
    ⟨lookup,fun _ _ _ read => read⟩
  exact notBody candidate.2.1 admitted
    (KeyArchive.universal candidate.2.1 candidate.2.2 bodyWF yes
      (admitted (num 1) z lookup) unchanged)

theorem none (candidate : Completion h root cut p (num 0) archive)
    (admitted : Assignment.Admissible (names h) e)
    (hit : mark p (head : M) e) : False :=
  notHead candidate.1 admitted ((candidate.2 head e).1 hit)

/-- One finite support is a live recursive certificate at every
challenge, although it has no global completion at any cutoff. -/
theorem circular (h root cut e : M)
    (admitted : Assignment.Admissible (names h) e) :
    ∃ p,
      (∀ c f, mark p c f ↔ c = (head : M) ∧ f = e) ∧
      (∀ b, Mask h root cut b p (num 0)) ∧
      Live h root cut p (num 0) ∧
      (¬ ∃ archive, Completion h root cut p (num 0) archive) ∧
      (∀ c f (P : Prop), Forces h root cut p (num 0) c f P) := by
  obtain ⟨p,singleton⟩ := Diagonal.singleton (head : M) e
  have marked : mark p (head : M) e := (singleton head e).mpr ⟨rfl,rfl⟩
  have impossible : ∀ archive, ¬ Completion h root cut p (num 0) archive :=
    fun _ table => none table admitted marked
  have forced (c f : M) (P : Prop) : Forces h root cut p (num 0) c f P :=
    fun archive table => (impossible archive table).elim
  have masks (b : M) : Mask h root cut b p (num 0) := by
    intro c f hit
    have positive : mark p c f := hit.resolve_right
      (fun bad => not_lt_zero _ (Names.bit_lt bad))
    obtain ⟨sameCode,sameEnv⟩ := (singleton c f).mp positive
    subst c f
    refine ⟨headWF,⟨num 1,body,.inr (.inr rfl)⟩,?_,?_⟩
    · intro i j x y _ _
      constructor
      · intro equal
        have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
        omega
      · intro equal
        have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
        omega
    · intro i a equal
      have binder : (num 1 : M) = i := (pair_inj (pair_inj equal).2).1
      have formula : (body : M) = a := (pair_inj (pair_inj (pair_inj equal).2).2).1
      subst i a
      constructor
      · intro _ z _ _
        obtain ⟨g,next⟩ := Choice.nextExists e (num 1) z
        exact ⟨g,next,forced body g True⟩
      · intro bad
        exact (not_lt_zero _ (Names.bit_lt bad)).elim
  refine ⟨p,singleton,masks,?_,?_,forced⟩
  · intro b
    exact ⟨p,num 0,masks b,⟨fun _ _ hit => hit,fun _ _ hit => hit⟩⟩
  · rintro ⟨archive,table⟩
    exact impossible archive table

theorem slicedCompletion
    (singleton : ∀ c f, mark p c f ↔ c = (head : M) ∧ f = e)
    (rank : KeyDegree.Degree (head : M) r)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice (num 0) r v) :
    Completion h root cut u v (num 0) := by
  refine ⟨ArchiveCandidate.empty h root cut,?_⟩
  intro c f
  constructor
  · intro hit
    have old := left.forget hit
    obtain ⟨equal,_⟩ := (singleton c f).mp old
    subst c
    exact (left.rootExcluded rank hit).elim
  · intro hit
    exact (not_lt_zero _ (Names.bit_lt (right.forget hit))).elim

/-- The same body can no longer be forced true after a strict slice.
An explicit empty archive witnesses nonvacuity. -/
theorem slicedNotForced
    (admitted : Assignment.Admissible (names h) e)
    (singleton : ∀ c f, mark p c f ↔ c = (head : M) ∧ f = e)
    (rank : KeyDegree.Degree (head : M) r)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice (num 0) r v) :
    ¬ Forces h root cut u v (body : M) e True := by
  intro forced
  have complete : Completion h root cut u v (num 0) :=
    slicedCompletion singleton rank left right
  have yes := (forced (num 0) complete).mpr trivial
  exact notBody (KeyArchive.emptySafe h root) admitted yes

/-- The repair excludes all same-key source spellings at all
assignments, not merely the literal code used for the parent mark. -/
theorem slicedAliases {d f key z : M}
    (rank : KeyDegree.Degree (head : M) r)
    (first : Key.Graph (num 0) e (head : M) key)
    (other : Key.Graph (num 0) f d key)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v) :
    ¬ (mark u d z ∨ mark v d z) :=
  (RankPersistent.closed left right).excludesKey headWF rank first other

#print axioms circular
#print axioms slicedCompletion
#print axioms slicedNotForced
#print axioms slicedAliases
end LTF.RULES.RankTailFailure
