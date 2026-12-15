import LTF.RULES.RankTailFalseAlternative
import LTF.RULES.RankTailQueryWindows
import LTF.RULES.RankTailFiniteTableTests
import LTF.RULES.RankTailZeroJoint
import LTF.RULES.RankTailAtomicResponses

/-! A counterexample to unrestricted whole-bottom observation agreement.
The real finite maximum can optimize a universal key at a degree whose
rule window contains no representative of that key. We construct such
a Plan, an empty actual Mask, and an actual Best. The selected formula
is universally quantified negated reflexivity, so every actual checked
table rejects it. This concerns the proposed Best-to-prefix bridge;
it is not a counterexample to Joint or to the original Origin goals. -/
namespace LTF.RULES.RankTail.BlindWindow
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound z root rootEnv chosen r window : M}

private theorem degreeBelowPoint {c e : M}
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (otherWF : WF c) (other : Key.Graph (num 0) e c chosen) :
    lt r (pair c e) := by
  obtain ⟨q,otherRank⟩ := KeyDegree.total c
  have equal : r = q := Key.measureCoincide formed origin other rank otherRank
  have below : le r c := by
    rw [equal]
    exact KeyDegree.nonincrease otherWF otherRank
  exact lt_of_le_of_lt below (fst_lt_pair c e)

/-- This obstruction applies to all same-key spellings and environments,
not only to the displayed source formula. -/
theorem noBadTail (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (atRank : Lookup plan r window) (blind : le window r) :
    ¬ Coded.BadTail P h plan r chosen := by
  rintro (⟨x,y,a,d,e,w,lookup,small,_,wf,_,_,graph,_⟩ |
    ⟨i,a,b,e,w,lookup,small,_,wa,wb,_,graph,_,_⟩ |
    ⟨i,a,e,w,lookup,small,_,wf,graph,_⟩)
  · have same : w = window := Diagonal.unique lookup atRank
    have headPoint : lt (pair (atom 4 x a) e) w :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.leftSmall 3 (atom 4 x a) d)) small
    have lower := degreeBelowPoint formed rank origin
      (RawTree.wfAllIntro x wf) graph
    exact not_lt_of_le blind (same ▸ lt_trans lower headPoint)
  · have same : w = window := Diagonal.unique lookup atRank
    have headPoint : lt (pair (atom 4 i (atom 3 a b)) e) w :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b)))) small
    have lower := degreeBelowPoint formed rank origin
      (RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb)) graph
    exact not_lt_of_le blind (same ▸ lt_trans lower headPoint)
  · have same : w = window := Diagonal.unique lookup atRank
    have lower := degreeBelowPoint formed rank origin
      (RawTree.wfAllIntro i wf) graph
    exact not_lt_of_le blind (same ▸ lt_trans lower small)

/-- A real Best sets a blind universal key true unless an actual
negative window source forbids that value. -/
theorem forced (best : Coded.Best h p s plan top bound z)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (lower : lt r top) (small : lt chosen bound)
    (atRank : Lookup plan r window) (blind : le window r)
    (noNegative : ¬ Windows.Source h s plan top chosen) :
    Coded.Terminal z chosen := by
  apply Classical.byContradiction
  intro denied
  rcases best.falseAlternative formed rank origin universal lower small denied with
    negative | counter
  · exact noNegative negative
  · exact noBadTail formed rank origin atRank blind counter

private theorem away {old fresh indexCode value q x : M}
    (change : Assignment.Change old indexCode value fresh) (different : q ≠ indexCode)
    (read : Lookup fresh q x) : Lookup old q x := by
  obtain ⟨y,seen⟩ := Diagonal.existsLookup old q
  have equal : y = x := Diagonal.unique (change.2 q different y seen) read
  exact equal ▸ seen

private theorem beforeSucc {q n : M} (small : le q n) : q ≠ S n := by
  intro equal
  subst q
  exact not_lt_of_le small (lt_succ_self n)

/-- Append a genuine top window, retaining the previously built
window directly below it. -/
theorem appendTop {seed n initial middle old : M}
    (built : Windows.Plan (Windows.Cover seed) n middle old)
    (ordered : le initial middle) (covered : Windows.Cover seed initial middle) :
    ∃ fresh, Windows.Plan (Windows.Cover seed) (S n) initial fresh ∧
      Lookup fresh n middle := by
  obtain ⟨fresh,change⟩ := Assignment.replaceName (S n) initial old
  have retained : Lookup fresh n middle :=
    change.2 n (beforeSucc (le_refl n)) middle built.1
  refine ⟨fresh,⟨change.1,?_⟩,retained⟩
  intro q u v small high low
  rcases lt_succ.mp small with before | equal
  · have atQ : q ≠ S n := beforeSucc (.inl before)
    have atNext : S q ≠ S n :=
      fun same => lt_irrefl n (succ_inj same ▸ before)
    exact built.2 q u v before (away change atNext high) (away change atQ low)
  · subst q
    have upperEq : u = initial := Diagonal.unique high change.1
    have lowerEq : v = middle := Diagonal.unique low retained
    rw [upperEq,lowerEq]
    exact ⟨ordered,covered⟩

/-- Only the bottom window is enlarged. All nonzero rank lookups
and all real Cover requirements are retained. -/
theorem growBottom {seed n initial old bottom larger : M}
    (built : Windows.Plan (Windows.Cover seed) n initial old)
    (positive : lt (num 0) n)
    (first : Lookup old (num 0) bottom) (room : le bottom larger) :
    ∃ fresh, Assignment.Change old (num 0) larger fresh ∧
      Windows.Plan (Windows.Cover seed) n initial fresh := by
  obtain ⟨fresh,change⟩ := Assignment.replaceName (num 0) larger old
  have nonzero : n ≠ num 0 := by
    intro equal
    rw [equal] at positive
    exact lt_irrefl _ positive
  refine ⟨fresh,change,⟨change.2 n nonzero initial built.1,?_⟩⟩
  intro q u v small high low
  by_cases zero : q = num 0
  · subst q
    have before : Lookup old (S (num 0)) u :=
      away change (succ_ne_zero (num 0)) high
    have equal : v = larger := Diagonal.unique low change.1
    subst v
    have step := built.2 (num 0) u bottom small before first
    exact ⟨le_trans step.1 room,step.2.grow room⟩
  · exact built.2 q u v small
      (away change (succ_ne_zero q) high) (away change zero low)

def falseBody : M := Choice.negCode (atom 0 (num 0) (num 0))

def falseHead (i : M) : M := atom 4 i falseBody

theorem falseBodyWF : WF (falseBody (M := M)) :=
  RawTree.wfNegIntro (RawTree.wfEqIntro (num 0) (num 0))

theorem falseHeadWF (i : M) : WF (falseHead i) :=
  RawTree.wfAllIntro i falseBodyWF

/-- The structural degree retains the actual binder name. No
expansion of a giant closed arithmetic formula is used. -/
theorem binderBelow {i degree : M} (rank : Degree (falseHead i) degree) :
    lt i degree := by
  obtain ⟨scope,child,rfl,_,_⟩ := Norm.Graph.all rank
  exact Choice.leftSmall 4 i child

theorem tableRejects {i e cut table : M}
    (joint : GlobalFiniteTable h p s cut table)
    (admitted : Assignment.Admissible (names h) e)
    (point : lt (pair (falseHead i) e) cut) :
    ¬ mark table (falseHead i) e := by
  obtain ⟨row,family,matching⟩ := joint.1 (falseHead i) e admitted point
  have top := lt_succ_self (falseHead i)
  have bodySmall : lt (falseBody (M := M)) (S (falseHead i)) :=
    lt_trans (Choice.rightSmall 4 i falseBody) top
  have atomSmall : lt (atom 0 (num 0) (num 0) : M) (S (falseHead i)) :=
    lt_trans (Choice.negSmall (atom 0 (num 0) (num 0))) bodySmall
  intro marked
  have bodyTrue : bit row (falseBody (M := M)) :=
    family.2.2.2.2.1 i falseBody falseBodyWF top ((matching _ top).mpr marked)
  have denied : ¬ bit row (atom 0 (num 0) (num 0) : M) :=
    ((family.1.1 falseBody bodySmall (atom 0 (num 0) (num 0))).1 rfl).mp bodyTrue
  exact denied (family.2.2.2.2.2 (num 0) atomSmall)

private theorem zeroSource (h plan top key : M) :
    ¬ Windows.Source h (num 0) plan top key := by
  rintro ⟨c,e,q,w,hit,_⟩
  exact not_lt_zero _ (Names.bit_lt hit)

private theorem emptySlice (r : M) : RankSlice.Slice (num 0) r (num 0) := by
  intro c e
  constructor
  · intro hit
    exact (not_lt_zero _ (Names.bit_lt hit)).elim
  · exact fun yes => yes.1

/-- There are genuine atomic response tables at every cutoff for
the empty seed, at every slicing degree. No Joint hypothesis is used. -/
theorem emptyFamily (h r cut : M) :
    ∃ table, AtomicResponses.Family h r (num 0) (num 0) cut table := by
  obtain ⟨table,joint,atoms,_⟩ := Coded.zeroJoint (Mask.empty h cut)
    (fun _ _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim) cut
  refine ⟨table,⟨⟨num 0,num 0,num 0,num 0,Mask.empty h cut,
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,
    emptySlice r,emptySlice r,joint⟩,?_⟩⟩
  intro c e shape admitted point
  obtain ⟨i,j,equal | equal⟩ := shape
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact ((atoms i j e x y admitted left right).1 point).trans
      (Coded.equality (num 0) left right).symm
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact ((atoms i j e x y admitted left right).2 point).trans
      (Coded.membership (num 0) left right).symm

theorem emptyStable (h r cut : M) :
    ∃ table, AtomicResponses.Family h r (num 0) (num 0) cut table ∧
      ExtendibleTables.Extendible
        (AtomicResponses.Family h r (num 0) (num 0)) cut table :=
  ExtendibleTables.complete
    (AtomicResponses.familyDefined h r (num 0) (num 0))
    (AtomicResponses.familyClosed h r (num 0) (num 0))
    (emptyFamily h r) cut

theorem stableRejects {seedP seedS ceiling i e cut table : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h ceiling seedP seedS) cut table)
    (admitted : Assignment.Admissible (names h) e)
    (point : lt (pair (falseHead i) e) cut) :
    ¬ mark table (falseHead i) e := by
  obtain ⟨fresh,good,matching⟩ := stable cut (le_refl cut)
  obtain ⟨a,d,u,v,_,_,_,_,joint⟩ := good.1
  exact fun yes => tableRejects joint admitted point
    ((matching (pair (falseHead i) e) point).mp yes)

/-- Every displayed parameter is constructed below. In particular
the window and its degree are not assumed to satisfy an impossible
combination of Cover requirements. -/
structure Example (h : M) where
  binder : M
  degree : M
  window : M
  plan : M
  bottom : M
  bound : M
  key : M
  code : M
  rank : Degree (falseHead binder) degree
  blind : lt window degree
  built : Windows.Plan (Windows.Cover (num 0)) (S degree) (num 0) plan
  rankAt : Lookup plan degree window
  first : Lookup plan (num 0) bottom
  rootPoint : lt (pair (falseHead binder) (num 0)) bottom
  origin : Key.Graph (num 0) (num 0) (falseHead binder) key
  keys : ∀ c e key, lt (pair c e) bottom →
    Key.Graph (num 0) e c key → lt key bound
  masks : ∀ b, Mask h b (num 0) (num 0)
  best : Coded.Best h (num 0) (num 0) plan (S degree) bound code
  reads : Truncate.Read (Coded.Terminal code) (falseHead binder) (num 0)
  actual : ∃ table, AtomicResponses.Family h degree (num 0) (num 0) bottom table ∧
    ExtendibleTables.Extendible
      (AtomicResponses.Family h degree (num 0) (num 0)) bottom table

/-- Choose the expansion first, then a larger binder. Append the
top window and enlarge only index zero to include the displayed
false universal in the observation prefix. -/
theorem construct (h : M) : Nonempty (Example h) := by
  obtain ⟨w,ordered,covered⟩ := Windows.coverExists (num 0 : M) (num 0)
  let i := S w
  obtain ⟨r,degree⟩ := KeyDegree.total (falseHead i)
  have blind : lt w r := lt_trans (lt_succ_self w) (binderBelow degree)
  have rankPositive : lt (num 0) r := lt_of_le_of_lt (zero_le w) blind
  obtain ⟨old,built⟩ := Windows.build (num 0) r w
  obtain ⟨above,whole,rankAt⟩ := appendTop built ordered covered
  obtain ⟨oldBottom,atBottom⟩ := Diagonal.existsLookup above (num 0)
  let bottom := add oldBottom (S (pair (falseHead i) (num 0)))
  have room : le oldBottom bottom :=
    le_add_right oldBottom (S (pair (falseHead i) (num 0)))
  have point : lt (pair (falseHead i) (num 0)) bottom :=
    lt_of_lt_of_le (lt_succ_self (pair (falseHead i) (num 0)))
      (le_add_left oldBottom (S (pair (falseHead i) (num 0))))
  obtain ⟨plan,change,planGood⟩ :=
    growBottom whole (zero_lt_succ r) atBottom room
  have rankNonzero : r ≠ num 0 := by
    intro equal
    rw [equal] at rankPositive
    exact lt_irrefl _ rankPositive
  have atRank : Lookup plan r w := change.2 r rankNonzero w rankAt
  obtain ⟨key,origin⟩ := Key.total (num 0) (falseHead i) (num 0)
  obtain ⟨bound,keys⟩ := Key.pointBound bottom
  obtain ⟨initial,member⟩ :=
    Coded.initial (plan := plan) (top := S r) (bound := bound)
      (Mask.empty h (num 0))
      (fun key yes _ => (zeroSource h plan (S r) key yes).elim)
      (fun key yes => (zeroSource h plan (S r) key yes).elim)
  obtain ⟨code,best⟩ := Coded.choose member
  have value : Coded.Terminal code key :=
    forced best (falseHeadWF i) degree origin (Truncate.universalKey origin)
      (lt_succ_self r) (keys _ _ _ point origin) atRank (le_of_lt blind)
      (zeroSource h plan (S r) key)
  have reading : Truncate.Read (Coded.Terminal code) (falseHead i) (num 0) :=
    (Coded.readLeaf (z := code) ⟨i,falseBody,.inr (.inr rfl)⟩ origin).mpr value
  exact ⟨{
    binder := i
    degree := r
    window := w
    plan := plan
    bottom := bottom
    bound := bound
    key := key
    code := code
    rank := degree
    blind := blind
    built := planGood
    rankAt := atRank
    first := change.1
    rootPoint := point
    origin := origin
    keys := keys
    masks := Mask.empty h
    best := best
    reads := reading
    actual := emptyStable h r bottom
  }⟩

/-- Whole-bottom agreement fails even if the proposed table's
support is chosen freely. The contradiction uses only checked self,
reflexivity, and the Boolean negation law. -/
theorem Example.noAgreement (sample : Example h) {a d table : M}
    (joint : GlobalFiniteTable h a d sample.bottom table) :
    ¬ FiniteTableTests.Agrees (Coded.Terminal sample.code) h sample.bottom table := by
  have admitted : Assignment.Admissible (names h) (num 0 : M) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  intro matching
  exact tableRejects joint admitted sample.rootPoint
    ((matching _ _ (falseHeadWF sample.binder) admitted sample.rootPoint).mp sample.reads)

theorem Example.noStableAgreement (sample : Example h) {ceiling seedP seedS table : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h ceiling seedP seedS) sample.bottom table) :
    ¬ FiniteTableTests.Agrees (Coded.Terminal sample.code) h sample.bottom table := by
  have admitted : Assignment.Admissible (names h) (num 0 : M) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  intro matching
  exact stableRejects stable admitted sample.rootPoint
    ((matching _ _ (falseHeadWF sample.binder) admitted sample.rootPoint).mp sample.reads)

#print axioms noBadTail
#print axioms forced
#print axioms emptyStable
#print axioms construct
#print axioms Example.noAgreement
#print axioms Example.noStableAgreement
end LTF.RULES.RankTail.BlindWindow
