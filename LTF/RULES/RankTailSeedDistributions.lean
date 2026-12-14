import LTF.RULES.RankTailObservationFresh
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailTable
import LTF.RULES.PartialBound

/-! Distribution obligations of a fixed original positive support.
Every alias of one root contributes the same canonical consequent
at that root's original assignment. Its finite image is bounded
from the fixed source code, before choosing any responding mask.
The resulting goals are Boolean obligations, never source markers. -/
namespace LTF.RULES.RankTail.Conditional
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {i c a b e f key : M}

private theorem implicationKey {a b x y env : M}
    (left : Key.Graph (num 0) env a x)
    (right : Key.Graph (num 0) env b y) :
    Key.Graph (num 0) env (atom 3 a b) (atom 3 x y) := by
  obtain ⟨result,graph⟩ := Key.total env (atom 3 a b) (num 0)
  obtain ⟨u,v,equal,first,second⟩ := graph.imp
  rw [Key.unique first left,Key.unique second right] at equal
  exact equal ▸ graph

/-- Both children are aligned simultaneously. The source assignment
is unchanged, including the current value of its bound coordinate. -/
theorem distributionTail
    (formed : WF c) (wa : WF a) (fresh : Absent i a)
    (first : Key.Graph (num 0) e (atom 4 i c) key)
    (second : Key.Graph (num 0) f (atom 4 i (atom 3 a b)) key) :
    ∃ left right tailKey, c = atom 3 left right ∧
      WF left ∧ WF right ∧
      Key.Graph (num 0) e (atom 3 left (atom 4 i right)) tailKey ∧
      Key.Graph (num 0) f (atom 3 a (atom 4 i b)) tailKey := by
  obtain ⟨left,right,leftKey,shape,wl,leftGraph,aliasLeft⟩ :=
    leftFresh formed wa fresh first second
  obtain ⟨otherLeft,otherRight,rightKey,otherShape,rightGraph,aliasRight⟩ :=
    rightHead first second
  have equal : atom 3 left right = atom 3 otherLeft otherRight :=
    shape.symm.trans otherShape
  have leftEqual : left = otherLeft := (pair_inj (pair_inj equal).2).1
  have rightEqual : right = otherRight :=
    (pair_inj (pair_inj (pair_inj equal).2).2).1
  subst otherLeft otherRight
  have wr : WF right := (DistSyntax.wfImpChildren (shape ▸ formed)).2
  exact ⟨left,right,atom 3 leftKey rightKey,shape,wl,wr,
    implicationKey leftGraph rightGraph,implicationKey aliasLeft aliasRight⟩

#print axioms distributionTail
end LTF.RULES.RankTail.Conditional

namespace LTF.RULES.RankTail.SeedDistributions
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h seed rows goals : M}

/-- A single-valued syntactic map. There is at most one canonical
distribution consequent for each source pair. -/
def Projection (point result : M) :=
  ∃ i a b e,
    point = pair (atom 4 i (atom 3 a b)) e ∧
    result = pair (atom 3 a (atom 4 i b)) e

theorem projectionDefined : Definable₂ (Projection (M := M)) := by
  unfold Definable₂ Projection atom
  repeat' first
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem Projection.unique {point result other : M}
    (first : Projection point result) (second : Projection point other) :
    result = other := by
  obtain ⟨i,a,b,e,source,output⟩ := first
  obtain ⟨j,c,d,f,otherSource,otherOutput⟩ := second
  have heads := (pair_inj (source.symm.trans otherSource)).1
  have environments := (pair_inj (source.symm.trans otherSource)).2
  have binders : i = j := (pair_inj (pair_inj heads).2).1
  have bodies : atom 3 a b = atom 3 c d :=
    (pair_inj (pair_inj (pair_inj heads).2).2).1
  have left : a = c := (pair_inj (pair_inj bodies).2).1
  have right : b = d := (pair_inj (pair_inj (pair_inj bodies).2).2).1
  subst j c d f
  exact output.trans otherOutput.symm

/-- Only actual fresh catalogue rows create a demand.
No extra distribution condition is imposed on a nonfresh root. -/
def Demand (h seed rows tail env : M) :=
  ∃ i a b key x y f,
    tail = atom 3 a (atom 4 i b) ∧
    mark seed (atom 4 i (atom 3 a b)) env ∧ WF a ∧ WF b ∧
    Assignment.Admissible (names h) env ∧
    FiniteCut.At rows (atom 4 i (atom 3 x y)) (atom 3 x (atom 4 i y)) f ∧
    WF x ∧ WF y ∧ Absent i x ∧ Assignment.Admissible (names h) f ∧
    Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key ∧
    Key.Graph (num 0) f (atom 4 i (atom 3 x y)) key

def Goals (h seed rows goals : M) :=
  ∀ tail env, mark goals tail env ↔ Demand h seed rows tail env

theorem demandDefined (h seed rows : M) :
    Definable₂ (Demand h seed rows (M := M)) := by
  unfold Definable₂ Demand FiniteCut.At Absent atom
  repeat' first
    | apply app₄ Key.defGraph
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_ex

/-- The output bound depends only on the original positive support.
The catalogue and responding masks may subsequently be chosen. -/
theorem collect (seed : M) :
    ∃ bound, ∀ h rows, ∃ goals, lt goals (pow (num 2) bound) ∧
      Goals h seed rows goals ∧
      ∀ tail env, mark goals tail env → lt (pair tail env) bound := by
  obtain ⟨bound,bounded⟩ :=
    CodeMap.partialBounded projectionDefined
      (fun first second => Projection.unique first second) seed
  refine ⟨bound,?_⟩
  intro h rows
  let R := fun point : M => ∃ tail env,
    point = pair tail env ∧ Demand h seed rows tail env
  have defined : Definable R := by
    unfold Definable R
    apply dp_ex
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (demandDefined h seed rows) (dt_var 1) (dt_var 0))
  have pointBound : ∀ point, R point → lt point bound := by
    rintro point ⟨tail,env,rfl,i,a,b,key,x,y,f,rfl,marked,rest⟩
    exact bounded (pair (atom 4 i (atom 3 a b)) env)
      (pair (atom 3 a (atom 4 i b)) env) (Names.bit_lt marked)
      ⟨i,a,b,env,rfl,rfl⟩
  obtain ⟨goals,small,records⟩ := Coded.boundedCode defined bound pointBound
  have goalRecords : Goals h seed rows goals := by
    intro tail env
    constructor
    · intro hit
      obtain ⟨other,otherEnv,equal,demand⟩ := (records (pair tail env)).mp hit
      have parts := pair_inj equal
      simpa only [parts.1,parts.2] using demand
    · exact fun demand =>
        (records (pair tail env)).mpr ⟨tail,env,rfl,demand⟩
  exact ⟨goals,small,goalRecords,fun tail env hit =>
    pointBound (pair tail env) ((records (pair tail env)).mp hit)⟩

/-- Every actual same-key distribution row is covered by a goal at
the original marked root's assignment. -/
theorem Goals.cover (records : Goals h seed rows goals)
    {i body sourceEnv a b env key : M}
    (marked : mark seed (atom 4 i body) sourceEnv)
    (formed : WF body) (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (row : FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key) :
    ∃ tail tailKey, mark goals tail sourceEnv ∧ WF tail ∧
      Key.Graph (num 0) sourceEnv tail tailKey ∧
      Key.Graph (num 0) env (atom 3 a (atom 4 i b)) tailKey := by
  obtain ⟨left,right,tailKey,shape,wl,wr,rootTail,aliasTail⟩ :=
    Conditional.distributionTail formed wa fresh root aliasHead
  refine ⟨atom 3 left (atom 4 i right),tailKey,?_,
    RawTree.wfImpIntro wl (RawTree.wfAllIntro i wr),rootTail,aliasTail⟩
  exact (records _ _).mpr
    ⟨i,left,right,key,a,b,env,rfl,shape ▸ marked,wl,wr,sourceTyped,
      row,wa,wb,fresh,typed,shape ▸ root,aliasHead⟩

/-- Conversely, each coded goal retains an actual fresh row and
both full-consequent key graphs. It is not a hypothetical extra law. -/
theorem Goals.realize (records : Goals h seed rows goals)
    {tail env : M} (hit : mark goals tail env) :
    ∃ i a b f key,
      FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) f ∧
      WF a ∧ WF b ∧ Absent i a ∧
      Assignment.Admissible (names h) env ∧
      Assignment.Admissible (names h) f ∧ WF tail ∧
      Key.Graph (num 0) env tail key ∧
      Key.Graph (num 0) f (atom 3 a (atom 4 i b)) key := by
  obtain ⟨i,left,right,headKey,a,b,f,shape,marked,wl,wr,sourceTyped,
    row,wa,wb,fresh,typed,root,aliasHead⟩ := (records tail env).mp hit
  obtain ⟨otherLeft,otherRight,key,bodyShape,otherWL,otherWR,rootTail,aliasTail⟩ :=
    Conditional.distributionTail (RawTree.wfImpIntro wl wr) wa fresh root aliasHead
  have leftEqual : left = otherLeft := (pair_inj (pair_inj bodyShape).2).1
  have rightEqual : right = otherRight :=
    (pair_inj (pair_inj (pair_inj bodyShape).2).2).1
  subst otherLeft otherRight tail
  exact ⟨i,a,b,f,key,row,wa,wb,fresh,sourceTyped,typed,
    RawTree.wfImpIntro wl (RawTree.wfAllIntro i wr),rootTail,aliasTail⟩

/-- All same-key distribution tails for the fixed actual source
support and catalogue. Only the original root assignment is fixed. -/
def AllRows (P : M → Prop) (h seed rows : M) :=
  ∀ i body sourceEnv a b env key,
    mark seed (atom 4 i body) sourceEnv →
    WF body → Assignment.Admissible (names h) sourceEnv →
    FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env →
    WF a → WF b → Absent i a → Assignment.Admissible (names h) env →
    Key.Graph (num 0) sourceEnv (atom 4 i body) key →
    Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key →
    Truncate.Read P (atom 3 a (atom 4 i b)) env

/-- The finite set is an exact reduction, including the converse.
It is not an assumed closure of the original table family. -/
theorem Goals.readingIff {P : M → Prop} (records : Goals h seed rows goals) :
    FiniteCut.Demands P goals ↔ AllRows P h seed rows := by
  constructor
  · intro demands i body sourceEnv a b env key
      marked formed sourceTyped row wa wb fresh typed root aliasHead
    obtain ⟨tail,tailKey,hit,_,first,second⟩ :=
      records.cover marked formed sourceTyped row wa wb fresh typed root aliasHead
    exact (Truncate.readAt second).mpr
      ((Truncate.readAt first).mp (demands _ _ hit))
  · intro every tail env hit
    obtain ⟨i,left,right,headKey,a,b,f,shape,marked,wl,wr,sourceTyped,
      row,wa,wb,fresh,typed,root,aliasHead⟩ := (records tail env).mp hit
    have yes := every i (atom 3 left right) env a b f headKey
      marked (RawTree.wfImpIntro wl wr) sourceTyped
      row wa wb fresh typed root aliasHead
    obtain ⟨otherLeft,otherRight,key,bodyShape,_,_,rootTail,aliasTail⟩ :=
      Conditional.distributionTail (RawTree.wfImpIntro wl wr) wa fresh root aliasHead
    have leftEqual : left = otherLeft := (pair_inj (pair_inj bodyShape).2).1
    have rightEqual : right = otherRight :=
      (pair_inj (pair_inj (pair_inj bodyShape).2).2).1
    subst otherLeft otherRight tail
    exact (Truncate.readAt rootTail).mpr ((Truncate.readAt aliasTail).mp yes)

/-- The complete goal, rather than only its right universal, belongs
to the strict Boolean hull below its actual original source degree. -/
theorem Goals.lower (records : Goals h seed rows goals)
    {top tail env : M}
    (ranks : ∀ c e, mark seed c e →
      ∃ degree, KeyDegree.Degree c degree ∧ le degree top)
    (hit : mark goals tail env) : RankBoolean.Hull top tail := by
  obtain ⟨i,a,b,key,x,y,f,shape,marked,wa,wb,rest⟩ :=
    (records tail env).mp hit
  obtain ⟨degree,rank,within⟩ := ranks _ _ marked
  rw [shape]
  exact DistRank.consequentBelow wa wb rank within

/-- This is an actual same-table consumer. The only new Boolean
demands are the finite canonical goals; every alias is discharged by
the table's existing value-key coherence. -/
theorem Goals.tableRows (records : Goals h seed rows goals)
    {p s cut table bound : M}
    (joint : GlobalFiniteTable h p s cut table)
    (bounded : ∀ tail env, mark goals tail env → lt (pair tail env) bound)
    (room : le (add bound rows) cut)
    (satisfied : ∀ tail env, mark goals tail env → mark table tail env)
    {i body sourceEnv a b env key : M}
    (marked : mark seed (atom 4 i body) sourceEnv)
    (formed : WF body) (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (row : FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key) :
    mark table (atom 3 a (atom 4 i b)) env := by
  obtain ⟨tail,tailKey,hit,wfTail,first,second⟩ :=
    records.cover marked formed sourceTyped row wa wb fresh typed root aliasHead
  have leftSmall := lt_of_lt_of_le (bounded _ _ hit)
    (le_trans (le_add_right bound rows) room)
  have rightSmall : lt (pair (atom 3 a (atom 4 i b)) env) cut :=
    lt_of_lt_of_le (lt_trans (snd_lt_pair _ _) (Names.bit_lt row))
      (le_trans (le_add_left bound rows) room)
  exact (joint.2 tail sourceEnv (atom 3 a (atom 4 i b)) env tailKey
    leftSmall rightSmall wfTail (RawTree.wfImpIntro wa (RawTree.wfAllIntro i wb))
    sourceTyped typed first second).mp (satisfied _ _ hit)

#print axioms Projection.unique
#print axioms collect
#print axioms Goals.cover
#print axioms Goals.realize
#print axioms Goals.readingIff
#print axioms Goals.lower
#print axioms Goals.tableRows
end LTF.RULES.RankTail.SeedDistributions
