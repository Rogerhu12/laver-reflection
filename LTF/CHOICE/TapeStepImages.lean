import LTF.CHOICE.TapeTransferPoset
import LTF.CHOICE.TapeStepDC

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

namespace Step
variable (T : Step B F δ k m)
include T

theorem images (md : r d δ) (keys : Product r d δ U) (v : ColumnValues B d δ L)
    (p : Presents r d U L P) :
    ∃ Q G : LTF.CHOICE.Poset s, Carries r s k P Q ∧ m P.base = G.base ∧ m P.graph = G.graph ∧
      Presents s (k d) (k U) (m L) Q ∧ Presents s (k d) (m U) (m L) G ∧
      Product s (k d) (k δ) (k U) ∧ Product s (k d) (m δ) (m U) ∧
      ColumnValues F (k d) (m δ) (m L) := by
  have inc := T.inclusion.asTV d
  have mov := T.move.asTV d
  obtain ⟨Q,b,g,left⟩ := inc.posetImage p
  obtain ⟨G,a,z,big⟩ := mov.posetImage p
  have low := (inc.keyProduct _ _ _).mp keys
  have high := (mov.keyProduct _ _ _).mp keys
  have law := (columnLawIff B T.low.1).mpr v
  have u := (columnLawIff F (initialOrdinal T.initial δ T.low.1)).mp
    ((inc.columnLaw _ _ _).mp law)
  have w := (columnLawIff F T.high.1).mp ((mov.columnLaw _ _ _).mp law)
  rw [T.fixOrd _ md] at big high w
  have agree : ColumnValues F (k d) (k δ) (m L) :=
    fun j l => w j (T.high.1.1 _ T.larger _ l)
  exact ⟨Q,G,⟨T.initial,b,g⟩,a,z,left.changeValues F low u agree,big,low,high,w⟩

theorem fixedConditions (md : r d δ) (keys : Product r d δ U) (v : ColumnValues B d δ L)
    (p : Presents r d U L P) (q : P.Cond) : m q.val = k q.val :=
  T.fixed _ (((p.carrier _).mp q.property).low B T.regular md keys
    (fun i b u y a h o => (v b h i u a o y).mp))

theorem permitted (v : ColumnValues B d δ L) :
    ∀ b, r b δ → ∀ y, r y b → ∀ i u, r i d → OP r i b u → Reads r L u y := by
  intro b h y g i u j w
  have o := T.low.1.down h
  exact (v b h _ _ j w _).mpr (B.stageMono (B.succOrd o) (B.step b) _ (ordinalLow B o g))

theorem coverColumns (v : ColumnValues F (k d) (m δ) (m L)) :
    ColumnBounds r s k (k d) (m δ) (m L) := by
  apply columnBounds F T.initial T.high.1 (fun z => (T.range _).mpr ⟨z,rfl⟩)
  intro b h y g i u j w
  have o := T.high.1.down h
  exact (v b h _ _ j w _).mpr (F.stageMono (F.succOrd o) (F.step b) _ g)

#print axioms images
#print axioms fixedConditions
end Step
end LTF.CHOICE.Collapse
