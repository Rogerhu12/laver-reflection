import LTF.RULES.RankTailWindowObstruction
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailCodedSource
import LTF.RULES.RawFree

/-! A lower logical obstruction after one actual assignment update
must depend on the changed name. The old source assignment lies in
the lower rule window, so an invariant row would contradict the
same first-failure certificate there. Self uses its complete
implication for dependence, but keeps the universal head as its
actual window index. No source mark is transported. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h plan top body env updated name value degree ownWindow : M}

private theorem changedClause
    (predicate : Definable P) {head tail : M}
    (law : FiniteCut.Clause head tail) (rank : Degree head degree)
    (change : Assignment.Change env name value updated)
    (old : Truncate.Read P (atom 3 head tail) env)
    (yes : Truncate.Read P head updated)
    (no : ¬ Truncate.Read P tail updated) :
    Runs B.Raw.free (pair name (atom 3 head tail)) (num 1) := by
  apply Classical.byContradiction
  intro notFree
  have absent := RawTree.absentOfNotFree notFree
  obtain ⟨i,a,shape,wf⟩ := law.universalHead
  have headWF : WF head := shape.symm ▸ RawTree.wfAllIntro i wf
  have tailWF : WF tail := RankBoolean.formed (law.lower rank)
  have moved := (Truncate.fresh (P := P)
    (RawTree.wfImpIntro headWF tailWF) absent change).mp old
  exact no ((Truncate.implication predicate head tail updated).mp moved yes)

/-- This conclusion retains the actual indexed row, its raw
clause, and its current true/false readings. The original raw free-name test refers to
the full implication even in the self case. -/
theorem First.dependentAtOriginal
    (predicate : Definable P)
    (first : First P h plan top)
    (below : lt degree first.degree)
    (readWindow : Lookup plan degree ownWindow)
    (point : lt (pair body env) ownWindow)
    (typed : Assignment.Admissible (names h) env)
    (change : Assignment.Change env name value updated)
    (fault : LogicalFault P updated (S body) degree) :
    ∃ index head tail,
      lt index (S body) ∧
      (index = atom 3 head tail ∨ index = head) ∧
      FiniteCut.Clause head tail ∧ Degree head degree ∧
      Truncate.Read P head updated ∧
      ¬ Truncate.Read P tail updated ∧
      Runs B.Raw.free (pair name (atom 3 head tail)) (num 1) := by
  have previous (index : M) (small : lt index (S body)) :=
    first.earlier degree below index env ownWindow readWindow
      (MultiArchiveMax.pointSmall (lt_succ.mp small) point) typed
  rcases fault with
    ⟨x,y,a,d,small,wf,safe,sub,rank,yes,no⟩ |
    ⟨i,a,b,small,wa,wb,absent,rank,yes,condition,no⟩ |
    ⟨i,a,small,wf,rank,yes,no⟩
  · have law : FiniteCut.Clause (atom 4 x a) d :=
      .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    have old := (previous _ small).1 x y a d rfl wf safe sub rank
    exact ⟨KeyTruth.instCode x a d,atom 4 x a,d,small,.inl rfl,
      law,rank,yes,no,changedClause predicate law rank change old yes no⟩
  · have law : FiniteCut.Clause (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,absent⟩)
    have denied : ¬ Truncate.Read P (atom 3 a (atom 4 i b)) updated :=
      fun consequent => no
        ((Truncate.implication predicate a (atom 4 i b) updated).mp consequent condition)
    have old := (previous _ small).2.1 i a b rfl wa wb absent rank
    exact ⟨DistGeneral.code i a b,atom 4 i (atom 3 a b),
      atom 3 a (atom 4 i b),small,.inl rfl,law,rank,yes,denied,
      changedClause predicate law rank change old yes denied⟩
  · have law : FiniteCut.Clause (atom 4 i a) a :=
      .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    have old : Truncate.Read P (atom 3 (atom 4 i a) a) env :=
      (Truncate.implication predicate (atom 4 i a) a env).mpr
        ((previous _ small).2.2 i a rfl wf rank)
    exact ⟨atom 4 i a,atom 4 i a,a,small,.inr rfl,
      law,rank,yes,no,changedClause predicate law rank change old yes no⟩

/-- The original parent point supplies the entire old row window.
Only the update may lie outside it; no window bound is imposed on
that new assignment and no newly returned source code is budgeted. -/
theorem First.dependentAfterSource
    {seed n start sourceWindow : M}
    (predicate : Definable P)
    (first : First P h plan top)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n)
    (atSource : Lookup plan first.degree sourceWindow)
    (sourcePoint : lt (pair (atom 4 name body) env) sourceWindow)
    (typed : Assignment.Admissible (names h) env)
    (change : Assignment.Change env name value updated)
    (below : lt degree first.degree)
    (fault : LogicalFault P updated (S body) degree) :
    ∃ index head tail,
      lt index (S body) ∧
      (index = atom 3 head tail ∨ index = head) ∧
      FiniteCut.Clause head tail ∧ Degree head degree ∧
      Truncate.Read P head updated ∧
      ¬ Truncate.Read P tail updated ∧
      Runs B.Raw.free (pair name (atom 3 head tail)) (num 1) := by
  obtain ⟨ownWindow,readWindow⟩ := Diagonal.existsLookup plan degree
  have qInside : le first.degree n := le_trans (.inl first.below) within
  have room : le sourceWindow ownWindow :=
    built.monotone (.inl below) qInside atSource readWindow
  have originalPoint : lt (pair body env) ownWindow :=
    lt_of_lt_of_le
      (MultiArchiveMax.pointSmall
        (.inl (Choice.rightSmall 4 name body)) sourcePoint) room
  exact First.dependentAtOriginal predicate first below readWindow originalPoint
    typed change fault

#print axioms First.dependentAtOriginal
#print axioms First.dependentAfterSource
end LTF.RULES.RankTail.LocalObstruction.Window

namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z b q window seed n start bottom : M}
variable {i a d env key value updated : M}

/-- A genuine source distribution with a counter at the actual
update cannot have a vacuous target binder, even when its body has
arbitrary nested quantifiers. The source's actual self response in
the original assignment supplies the missing truth. -/
theorem Candidate.counterTargetDepends
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Terminal z) h plan j)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key)
    (rank : Degree (atom 4 i (atom 3 a d)) q)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 4 i (atom 3 a d)) env) window)
    (formed : WF d)
    (condition : Truncate.Read (Terminal z) a env)
    (next : Next env i value updated)
    (counter : ¬ Truncate.Read (Terminal z) d updated) :
    Runs B.Raw.free (pair i d) (num 1) := by
  have self := candidate.sourceSelf source built within atBottom large
    earlier atWindow origin head rank typed small
  have yes := (Truncate.implication (terminalDefined z) a d env).mp self condition
  apply Classical.byContradiction
  intro notFree
  have absent := RawTree.absentOfNotFree notFree
  exact counter ((Truncate.fresh (P := Terminal z) formed absent next.1).mp yes)

#print axioms Candidate.counterTargetDepends
end LTF.RULES.RankTail.Coded
