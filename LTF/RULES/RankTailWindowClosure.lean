import LTF.RULES.RankTailWindowCut

/-! Actual Boolean descendants of bounded raw clauses retain the
strict degree and query-window margin of their major. The Plan
constructors take seed, length and start independently; no start
lower bound is silently added here. This proves query containment,
not consistency of an arbitrary finite maximum's observations. -/
namespace LTF.RULES.RankTail.WindowClosure
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (negCode Next)
open Tower (selector)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {seed n start plan q t upper lower head tail env c d : M}

/-- Only Boolean children are followed. A universal is a terminal
leaf for this traversal. The relation quantifies over actual finite
bit codes and has a finite exact code below every fixed root. -/
def Closed (nodes : M) :=
  (∀ a, bit nodes (negCode a) → bit nodes a) ∧
    ∀ a b, bit nodes (atom 3 a b) → bit nodes a ∧ bit nodes b

def Occurs (root child : M) :=
  ∀ nodes, Closed nodes → bit nodes root → bit nodes child

theorem occursDefined : Definable₂ (Occurs (M := M)) := by
  unfold Definable₂ Occurs Closed negCode atom
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem Occurs.refl (c : M) : Occurs c c :=
  fun _ _ hit => hit

theorem Occurs.trans (first : Occurs c d) {f : M} (second : Occurs d f) :
    Occurs c f :=
  fun nodes closed hit => second nodes closed (first nodes closed hit)

theorem negChild (a : M) : Occurs (negCode a) a :=
  fun _ closed hit => closed.1 a hit

theorem impLeft (a b : M) : Occurs (atom 3 a b) a :=
  fun _ closed hit => (closed.2 a b hit).1

theorem impRight (a b : M) : Occurs (atom 3 a b) b :=
  fun _ closed hit => (closed.2 a b hit).2

theorem Occurs.below (visited : Occurs c d) : le d c := by
  have predicate : Definable (fun a : M => le a c) := by
    unfold Definable le
    exact dp_or (dp_lt (dt_var 0) (dt_const c))
      (dp_eq (dt_var 0) (dt_const c))
  obtain ⟨nodes,reads,_⟩ := Names.code_of predicate (S c)
    (fun _ small => lt_succ.mpr small)
  have closed : Closed nodes := by
    constructor
    · intro a hit
      exact (reads a).mpr
        (le_trans (le_of_lt (Choice.negSmall a)) ((reads _).mp hit))
    · intro a b hit
      have bounded := (reads _).mp hit
      exact ⟨(reads a).mpr
        (le_trans (le_of_lt (Choice.leftSmall 3 a b)) bounded),
        (reads b).mpr
          (le_trans (le_of_lt (Choice.rightSmall 3 a b)) bounded)⟩
  exact (reads d).mp (visited nodes closed ((reads c).mpr (le_refl c)))

/-- Exact PA-internal enumeration, not an external syntax tree. -/
theorem collect (root : M) :
    ∃ nodes, (∀ c, bit nodes c ↔ Occurs root c) ∧
      Closed nodes ∧ bit nodes root := by
  have predicate : Definable (Occurs root) :=
    app₂ occursDefined (dt_const root) (dt_var 0)
  obtain ⟨nodes,reads,_⟩ := Names.code_of predicate (S root)
    (fun _ visited => lt_succ.mpr (Occurs.below visited))
  refine ⟨nodes,reads,?_,(reads root).mpr (Occurs.refl root)⟩
  constructor
  · intro a hit
    exact (reads a).mpr (Occurs.trans ((reads _).mp hit) (negChild a))
  · intro a b hit
    have parent := (reads _).mp hit
    exact ⟨(reads a).mpr (Occurs.trans parent (impLeft a b)),
      (reads b).mpr (Occurs.trans parent (impRight a b))⟩

theorem Occurs.hull (visited : Occurs c d)
    (member : RankBoolean.Hull q c) : RankBoolean.Hull q d := by
  have predicate : Definable (fun a : M => le a c ∧ RankBoolean.Hull q a) := by
    unfold Definable le
    exact dp_and
      (dp_or (dp_lt (dt_var 0) (dt_const c)) (dp_eq (dt_var 0) (dt_const c)))
      (app₁ (RankBoolean.defined q) (dt_var 0))
  obtain ⟨nodes,reads,_⟩ := Names.code_of predicate (S c)
    (fun _ yes => lt_succ.mpr yes.1)
  have closed : Closed nodes := by
    constructor
    · intro a hit
      have yes := (reads _).mp hit
      exact (reads a).mpr
        ⟨le_trans (le_of_lt (Choice.negSmall a)) yes.1,RankBoolean.negative yes.2⟩
    · intro a b hit
      have yes := (reads _).mp hit
      have children := RankBoolean.implication yes.2
      exact ⟨(reads a).mpr
        ⟨le_trans (le_of_lt (Choice.leftSmall 3 a b)) yes.1,children.1⟩,
        (reads b).mpr
          ⟨le_trans (le_of_lt (Choice.rightSmall 3 a b)) yes.1,children.2⟩⟩
  exact ((reads d).mp
    (visited nodes closed ((reads c).mpr ⟨le_refl c,member⟩))).2

theorem tailPoint (row : FiniteCut.AtWindow upper head tail env) :
    lt (pair tail env) upper := by
  rcases row.2 with point | ⟨i,equal,point⟩
  · exact MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 head tail)) point
  · have below : lt tail head := by
      rw [equal]
      exact Choice.rightSmall 4 i tail
    exact MultiArchiveMax.pointSmall (le_of_lt below) point

/-- The actual substituted target and its actual environment are
bounded by the full raw row. No bound on y is assumed or needed. -/
theorem instanceTarget {x y a target e window : M}
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a target)
    (degree : Degree (atom 4 x a) q)
    (point : lt (pair (KeyTruth.instCode x a target) e) window) :
    RankSlice.Family q target ∧ lt (pair target e) window := by
  obtain ⟨r,rank⟩ := KeyDegree.total target
  exact ⟨⟨RawTree.substWF wf sub,r,rank,
    KeyDegree.substitutedBelow wf safe sub degree rank⟩,
    MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 (atom 4 x a) target)) point⟩

/-- All Boolean leaves of all three genuine raw consequents enter
their own rank window. The input still uses the full original row
point, including the actual substituted target. -/
theorem clauseLeaf
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le q n) (atMajor : Lookup plan q upper)
    (row : FiniteCut.AtWindow upper head tail env)
    (major : Degree head q) (visited : Occurs tail c)
    (leaf : Free.Leaf c) (degree : Degree c t) :
    WF c ∧ lt t q ∧ lt (pair c env) upper ∧
      ∀ ownWindow, Lookup plan t ownWindow → lt (pair c env) ownWindow := by
  have member := Occurs.hull visited (row.1.lower major)
  obtain ⟨wf,r,rank,below⟩ := RankBoolean.leafFamily member leaf
  have equal : r = t := KeyDegree.unique rank degree
  have smaller : lt t q := equal ▸ below
  have point : lt (pair c env) upper :=
    MultiArchiveMax.pointSmall (Occurs.below visited) (tailPoint row)
  refine ⟨wf,smaller,point,?_⟩
  intro ownWindow atOwn
  exact lt_of_lt_of_le point
    (built.monotone (le_of_lt smaller) within atMajor atOwn)

/-- This is literally one of the original self requests counted by
MajorWindow, not a new semantic closure condition. -/
theorem universalSelf {i body : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le q n) (atMajor : Lookup plan q upper)
    (row : FiniteCut.AtWindow upper head tail env)
    (major : Degree head q) (visited : Occurs tail (atom 4 i body))
    (degree : Degree (atom 4 i body) t) :
    lt t q ∧ ∀ ownWindow, Lookup plan t ownWindow →
      FiniteCut.AtWindow ownWindow (atom 4 i body) body env := by
  obtain ⟨wf,smaller,_,points⟩ :=
    clauseLeaf built within atMajor row major visited
      ⟨i,body,.inr (.inr rfl)⟩ degree
  refine ⟨smaller,?_⟩
  intro ownWindow atOwn
  exact ⟨.inr (.inr ⟨i,body,rfl,rfl,NormImages.wfAll wf⟩),
    .inr ⟨i,rfl,points ownWindow atOwn⟩⟩

/-- The strict major-to-leaf margin pays for the actual selector
query. Its body is a new graded observation at the leaf's own degree
and window, including when that body has a large Boolean code. -/
theorem universalUpdate {i body value updated : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le q n) (atMajor : Lookup plan q upper)
    (row : FiniteCut.AtWindow upper head tail env)
    (major : Degree head q) (visited : Occurs tail (atom 4 i body))
    (degree : Degree (atom 4 i body) t)
    (selected : Choice.chart selector i body env value)
    (nextValue : Next env i value updated)
    (atOwn : Lookup plan t lower) :
    RankBoolean.Hull t body ∧ lt (pair body updated) lower := by
  obtain ⟨wf,smaller,point,_⟩ :=
    clauseLeaf built within atMajor row major visited
      ⟨i,body,.inr (.inr rfl)⟩ degree
  have bodyWF : WF body := NormImages.wfAll wf
  obtain ⟨r,bodyRank⟩ := KeyDegree.total body
  have member : RankBoolean.Hull t body :=
    RankBoolean.base ⟨bodyWF,r,bodyRank,KeyDegree.forallBody bodyWF degree bodyRank⟩
  have expanded : lt (pair (atom 4 i body) env) (S (add seed upper)) :=
    lt_of_lt_of_le point
      (le_trans (le_add_left seed upper) (le_of_lt (lt_succ_self _)))
  have covered := built.coverBelow smaller within atMajor atOwn
  obtain ⟨_,query,_⟩ := covered.2 i body body env env expanded expanded
    value selected updated updated nextValue nextValue
  exact ⟨member,query⟩

/-- A lookup at any raw substitution name is an actual permitted
selector value. In particular an absent source variable does not
require a fictitious upper bound on the unused name argument. -/
theorem universalLookupUpdate {i body name value updated : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le q n) (atMajor : Lookup plan q upper)
    (row : FiniteCut.AtWindow upper head tail env)
    (major : Degree head q) (visited : Occurs tail (atom 4 i body))
    (degree : Degree (atom 4 i body) t)
    (lookup : Lookup env name value) (nextValue : Next env i value updated)
    (atOwn : Lookup plan t lower) :
    RankBoolean.Hull t body ∧ lt (pair body updated) lower :=
  universalUpdate built within atMajor row major visited degree
    (Tower.available i body env name value lookup) nextValue atOwn

/-- The source-cut condition actually used to exclude the blind
example is explicit. Merely having a Plan does not imply it. -/
theorem sourceVisible {source e : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le q n) (atRank : Lookup plan q upper)
    (formed : WF source) (degree : Degree source q)
    (point : lt (pair source e) start) :
    lt (pair source e) upper ∧ lt q upper := by
  have ordered : le start upper :=
    built.monotone within (le_refl n) built.1 atRank
  have here : lt (pair source e) upper := lt_of_lt_of_le point ordered
  exact ⟨here,lt_of_le_of_lt (KeyDegree.nonincrease formed degree)
    (lt_trans (fst_lt_pair source e) here)⟩

/-- This additional input would rule out every degree-blind window,
but it is not a conclusion of Windows.build. -/
theorem noBlindIfStartLarge
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (startRoom : le n start) (inside : lt q n)
    (atRank : Lookup plan q upper) : lt q upper :=
  lt_of_lt_of_le inside
    (le_trans startRoom
      (built.monotone (le_of_lt inside) (le_refl n) built.1 atRank))

#print axioms collect
#print axioms Occurs.hull
#print axioms instanceTarget
#print axioms clauseLeaf
#print axioms universalSelf
#print axioms universalUpdate
#print axioms universalLookupUpdate
#print axioms sourceVisible
#print axioms noBlindIfStartLarge
end LTF.RULES.RankTail.WindowClosure
