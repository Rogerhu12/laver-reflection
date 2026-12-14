import LTF.RULES.RankTailPatchDist
import LTF.RULES.RankTailConditionalFinite

/-! Internally finite universal clauses and an exact positive
cofactor. A selected universal key is eliminated from the finite row
set; its consequents become one actual finite source-pair set of
strictly lower Boolean obligations. They are not relabelled as signed
mask assertions. -/
namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {rows kept goals chosen r rootBody rootEnv binder head tail env : M}

/-- These are precisely the three quantified clauses in a checked
table. Propositional laws are already built into Read; equality is
handled by actual value-key agreement. -/
def Clause (head tail : M) :=
  (∃ x y a, head = atom 4 x a ∧ WF a ∧ Safe x y a ∧ Subst x y a tail) ∨
  (∃ x a b, head = atom 4 x (atom 3 a b) ∧
    tail = atom 3 a (atom 4 x b) ∧ WF a ∧ WF b ∧ Absent x a) ∨
  (∃ x a, head = atom 4 x a ∧ tail = a ∧ WF a)

def At (rows head tail env : M) := bit rows (pair head (pair tail env))
def Valid (rows : M) := ∀ head tail env, At rows head tail env → Clause head tail
def AtMost (r rows : M) :=
  ∀ head tail env, At rows head tail env → ∃ q, Degree head q ∧ le q r
def Satisfied (P : M → Prop) (rows : M) :=
  ∀ head tail env, At rows head tail env → (Read P head env → Read P tail env)
def Demands (P : M → Prop) (goals : M) :=
  ∀ tail env, mark goals tail env → Read P tail env

theorem clauseDefined : Definable₂ (Clause (M := M)) := by
  unfold Definable₂ Clause
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · apply app₁ NormImages.wfDefined
      apply dt_var
    apply dp_and
    · unfold Safe
      apply app₂ (RawRec.runDef (M := M) B.Raw.safe)
      · repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
    · unfold Subst
      apply app₂ (RawRec.runDef (M := M) B.Raw.subst)
      · repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_var
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · apply app₁ NormImages.wfDefined
      apply dt_var
    apply dp_and
    · apply app₁ NormImages.wfDefined
      apply dt_var
    · unfold Absent
      apply app₂ (RawRec.runDef (M := M) B.Raw.free)
      · repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · exact dp_eq (dt_var _) (dt_var _)
    · apply app₁ NormImages.wfDefined
      apply dt_var

theorem Clause.universalHead (law : Clause head tail) : ∃ i a, head = atom 4 i a ∧ WF a := by
  rcases law with ⟨i,j,a,equal,wf,_,_⟩ |
    ⟨i,a,b,equal,_,wa,wb,_⟩ | ⟨i,a,equal,_,wf⟩
  · exact ⟨i,a,equal,wf⟩
  · exact ⟨i,atom 3 a b,equal,RawTree.wfImpIntro wa wb⟩
  · exact ⟨i,a,equal,wf⟩

/-- The complete consequent, including distribution's implication,
is in the strict lower Boolean hull of its real major degree. -/
theorem Clause.lower (law : Clause head tail) {q : M} (rank : Degree head q) :
    RankBoolean.Hull q tail := by
  rcases law with ⟨i,j,a,headEqual,wf,safe,sub⟩ |
    ⟨i,a,b,headEqual,tailEqual,wa,wb,_⟩ |
    ⟨i,a,headEqual,tailEqual,wf⟩
  · have sourceRank : Degree (atom 4 i a) q := headEqual ▸ rank
    obtain ⟨d,result⟩ := KeyDegree.total tail
    exact RankBoolean.base
      ⟨RawTree.substWF wf sub,d,result,
        KeyDegree.substitutedBelow wf safe sub sourceRank result⟩
  · have sourceRank : Degree (atom 4 i (atom 3 a b)) q := headEqual ▸ rank
    rw [tailEqual]
    exact DistRank.consequent wa wb sourceRank
  · have sourceRank : Degree (atom 4 i a) q := headEqual ▸ rank
    rw [tailEqual]
    obtain ⟨d,result⟩ := KeyDegree.total a
    exact RankBoolean.base ⟨wf,d,result,KeyDegree.forallBody wf sourceRank result⟩

def Split (chosen rows kept goals : M) :=
  (∀ head tail env, At kept head tail env ↔
    At rows head tail env ∧ ¬ Key.Graph (num 0) env head chosen) ∧
  (∀ tail env, mark goals tail env ↔
    ∃ head, At rows head tail env ∧ Key.Graph (num 0) env head chosen)

/-- Both the residual rows and the image of their selected tails are
encoded by actual internal finite bit sets. -/
theorem split (chosen rows : M) : ∃ kept goals, Split chosen rows kept goals := by
  let K := fun z => ∃ head tail env, z = pair head (pair tail env) ∧
    At rows head tail env ∧ ¬ Key.Graph (num 0) env head chosen
  let G := fun z => ∃ head tail env, z = pair tail env ∧
    At rows head tail env ∧ Key.Graph (num 0) env head chosen
  have dk : Definable K := by
    unfold Definable K At
    repeat' first
      | apply app₄ Key.defGraph
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_not
      | apply dp_and
      | apply dp_ex
  have dg : Definable G := by
    unfold Definable G At
    repeat' first
      | apply app₄ Key.defGraph
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_and
      | apply dp_ex
  obtain ⟨kept,readKept,_⟩ := Names.code_of dk rows (by
    rintro z ⟨head,tail,env,rfl,hit,_⟩
    exact Names.bit_lt hit)
  obtain ⟨goals,readGoals,_⟩ := Names.code_of dg rows (by
    rintro z ⟨head,tail,env,rfl,hit,_⟩
    exact lt_trans (snd_lt_pair head (pair tail env)) (Names.bit_lt hit))
  refine ⟨kept,goals,?_,?_⟩
  · intro head tail env
    constructor
    · intro hit
      obtain ⟨otherHead,otherTail,otherEnv,equal,old,notKey⟩ :=
        (readKept (pair head (pair tail env))).mp hit
      have first := pair_inj equal
      have second := pair_inj first.2
      simpa only [first.1,second.1,second.2] using (And.intro old notKey)
    · rintro ⟨old,notKey⟩
      exact (readKept (pair head (pair tail env))).mpr
        ⟨head,tail,env,rfl,old,notKey⟩
  · intro tail env
    constructor
    · intro hit
      obtain ⟨head,otherTail,otherEnv,equal,old,sameKey⟩ :=
        (readGoals (pair tail env)).mp hit
      have parts := pair_inj equal
      simpa only [parts.1,parts.2] using
        (show ∃ head, At rows head otherTail otherEnv ∧
          Key.Graph (num 0) otherEnv head chosen from ⟨head,old,sameKey⟩)
    · rintro ⟨head,old,sameKey⟩
      exact (readGoals (pair tail env)).mpr ⟨head,tail,env,rfl,old,sameKey⟩

theorem Split.valid (splitting : Split chosen rows kept goals) (valid : Valid rows) :
    Valid kept :=
  fun head tail env hit => valid head tail env ((splitting.1 head tail env).mp hit).1

theorem Split.atMost (splitting : Split chosen rows kept goals) (bounded : AtMost r rows) :
    AtMost r kept :=
  fun head tail env hit => bounded head tail env ((splitting.1 head tail env).mp hit).1

theorem Split.goalsLower (splitting : Split chosen rows kept goals)
    (valid : Valid rows) (bounded : AtMost r rows) :
    ∀ c e, mark goals c e → RankBoolean.Hull r c := by
  intro c e hit
  obtain ⟨head,old,_⟩ := (splitting.2 c e).mp hit
  obtain ⟨q,rank,small⟩ := bounded head c e old
  exact RankBoolean.mono ((valid head c e old).lower rank) small

theorem Split.noSelected (splitting : Split chosen rows kept goals)
    (hit : At kept head tail env) : ¬ Key.Graph (num 0) env head chosen :=
  ((splitting.1 head tail env).mp hit).2

private theorem retainedHead (predicate : Definable P)
    (law : Clause head tail) {q : M} (degree : Degree head q) (small : le q r)
    (other : ¬ Key.Graph (num 0) env head chosen) :
    Read (Patch.Terminal P r chosen) head env ↔ Read P head env := by
  obtain ⟨i,a,rfl,wf⟩ := law.universalHead
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i a) (num 0)
  have different : key ≠ chosen := fun equal => other (equal ▸ graph)
  have equation := Patch.head (r := r) (chosen := chosen) predicate wf graph degree
  constructor
  · intro yes
    rcases equation.mp yes with ⟨old,_⟩ | equal
    · exact old
    · exact (different equal).elim
  · exact fun yes => equation.mpr (.inl ⟨yes,small⟩)

private theorem raisedHead (predicate : Definable P)
    (law : Clause head tail) {q : M} (degree : Degree head q)
    (same : Key.Graph (num 0) env head chosen) :
    Read (Patch.Terminal P r chosen) head env := by
  obtain ⟨i,a,rfl,wf⟩ := law.universalHead
  exact (Patch.head (r := r) (chosen := chosen) predicate wf same degree).mpr (.inr rfl)

/-- This is an exact one-step elimination, including every same-key
source spelling in the finite rows. The residual obligations are the
actual lower consequents, not assumed logical theorems. -/
theorem cofactorTrue (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) r)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (valid : Valid rows) (bounded : AtMost r rows)
    (splitting : Split chosen rows kept goals) :
    Satisfied (Patch.Terminal P r chosen) rows ↔
      Satisfied P kept ∧ Demands P goals := by
  have tailSame (head tail env : M) (hit : At rows head tail env) :
      Read (Patch.Terminal P r chosen) tail env ↔ Read P tail env := by
    obtain ⟨q,degree,small⟩ := bounded head tail env hit
    exact Patch.lowerRead predicate (RawTree.wfAllIntro binder formed) rank origin
      (RankBoolean.mono ((valid head tail env hit).lower degree) small)
  constructor
  · intro allRows
    constructor
    · intro head tail env hit yes
      have old := (splitting.1 head tail env).mp hit
      obtain ⟨q,degree,small⟩ := bounded head tail env old.1
      have atHead := (retainedHead predicate (valid head tail env old.1)
        degree small old.2).mpr yes
      exact (tailSame head tail env old.1).mp (allRows head tail env old.1 atHead)
    · intro tail env hit
      obtain ⟨head,old,same⟩ := (splitting.2 tail env).mp hit
      obtain ⟨q,degree,_⟩ := bounded head tail env old
      have atHead := raisedHead (r := r) predicate (valid head tail env old) degree same
      exact (tailSame head tail env old).mp (allRows head tail env old atHead)
  · rintro ⟨remaining,demands⟩
    intro head tail env hit yes
    by_cases same : Key.Graph (num 0) env head chosen
    · exact (tailSame head tail env hit).mpr
        (demands tail env ((splitting.2 tail env).mpr ⟨head,hit,same⟩))
    · obtain ⟨q,degree,small⟩ := bounded head tail env hit
      have before := (retainedHead predicate (valid head tail env hit)
        degree small same).mp yes
      exact (tailSame head tail env hit).mpr
        (remaining head tail env ((splitting.1 head tail env).mpr ⟨hit,same⟩) before)

/-- The transformed finite cut is constructed, not supplied as an
abstract lower-theory consistency parameter. -/
theorem eliminateTrue (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) r)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (valid : Valid rows) (bounded : AtMost r rows) :
    ∃ kept goals, Split chosen rows kept goals ∧ Valid kept ∧ AtMost r kept ∧
      (∀ c e, mark goals c e → RankBoolean.Hull r c) ∧
      (Satisfied (Patch.Terminal P r chosen) rows ↔
        Satisfied P kept ∧ Demands P goals) := by
  obtain ⟨kept,goals,splitting⟩ := split chosen rows
  exact ⟨kept,goals,splitting,splitting.valid valid,splitting.atMost bounded,
    splitting.goalsLower valid bounded,
    cofactorTrue predicate formed rank origin valid bounded splitting⟩

#print axioms clauseDefined
#print axioms split
#print axioms Clause.lower
#print axioms cofactorTrue
#print axioms eliminateTrue
end LTF.RULES.RankTail.FiniteCut
