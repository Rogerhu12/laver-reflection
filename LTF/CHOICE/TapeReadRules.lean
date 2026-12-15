import LTF.CHOICE.TapeInternal
import LTF.H6.AgreementAtoms

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})
open Diagonal (atom)
open Choice (negCode)
open RawTree
variable {i j n p t u : M}

open LTF.LA2.Checker (WF)

theorem equalAt (i j : M) : D.ReadsAs A x₀ (atom 0 i j)
    (fun e => (D.names A x₀).value e i = (D.names A x₀).value e j) := by
  intro n h F T frame
  have hi := lt_of_lt_of_le (lowerLeft 0 i j) h
  have hj := lt_of_lt_of_le (lowerRight 0 i j) h
  have a := D.below hi
  have b := D.below hj
  refine ⟨frame.1.1.1 _ _ _ ⟨a,b,.inl (D.treeEq i j)⟩,?_⟩
  intro e s l
  have m := (TOP2.mapsTo_iff _ _ _).mp l.1
  have rule := (frame.2.2 s m).1 _ _ _ ⟨a,b,D.treeEq i j⟩
  exact (rule.trans (Atomic.valuesAt Eq (Atomic.single m.1) (l.2 _ hi) (l.2 _ hj))).trans
    ⟨Subtype.ext,congrArg Subtype.val⟩

theorem memberAt (i j : M) : D.ReadsAs A x₀ (atom 1 i j)
    (fun e => r ((D.names A x₀).value e i).val ((D.names A x₀).value e j).val) := by
  intro n h F T frame
  have hi := lt_of_lt_of_le (lowerLeft 1 i j) h
  have hj := lt_of_lt_of_le (lowerRight 1 i j) h
  have a := D.below hi
  have b := D.below hj
  refine ⟨frame.1.1.1 _ _ _ ⟨a,b,.inr (D.treeMem i j)⟩,?_⟩
  intro e s l
  have m := (TOP2.mapsTo_iff _ _ _).mp l.1
  have rule := (frame.2.2 s m).2.1 _ _ _ ⟨a,b,D.treeMem i j⟩
  exact rule.trans (Atomic.valuesAt r (Atomic.single m.1) (l.2 _ hi) (l.2 _ hj))

theorem negativeAt (a : D.Correct A x₀ i) :
    D.ReadsAs A x₀ (negCode i) (fun e => ¬ D.Sat A x₀ i e) := by
  intro n h F T frame
  obtain ⟨g,k⟩ := a n (le_of_lt (lt_of_lt_of_le (lowerNeg i) h)) F T frame
  refine ⟨frame.1.1.2.1 _ _ ⟨g,D.treeNeg i⟩,?_⟩
  intro e s l
  have m := (TOP2.mapsTo_iff _ _ _).mp l.1
  have rule := (frame.2.2 s m).2.2.1 _ _ ⟨g,D.treeNeg i⟩
  exact rule.trans (not_congr (k e s l))

theorem implicationAt (a : D.Correct A x₀ i) (b : D.Correct A x₀ j) :
    D.ReadsAs A x₀ (atom 3 i j) (fun e => D.Sat A x₀ i e → D.Sat A x₀ j e) := by
  intro n h F T frame
  obtain ⟨g,k⟩ := a n (le_of_lt (lt_of_lt_of_le (lowerLeft 3 i j) h)) F T frame
  obtain ⟨u,v⟩ := b n (le_of_lt (lt_of_lt_of_le (lowerRight 3 i j) h)) F T frame
  refine ⟨frame.1.1.2.2.1 _ _ _ ⟨g,u,D.treeImp i j⟩,?_⟩
  intro e s l
  have m := (TOP2.mapsTo_iff _ _ _).mp l.1
  have rule := (frame.2.2 s m).2.2.2.1 _ _ _ ⟨g,u,D.treeImp i j⟩
  exact rule.trans (imp_congr (k e s l) (v e s l))

theorem everyAt (i : M) (a : D.Correct A x₀ j) :
    D.ReadsAs A x₀ (atom 4 i j) (fun e => ∀ x, D.Sat A x₀ j ((D.names A x₀).put e i x)) := by
  intro n h F T frame
  have hi := lt_of_lt_of_le (lowerLeft 4 i j) h
  have b := D.below hi
  obtain ⟨g,k⟩ := a n (le_of_lt (lt_of_lt_of_le (lowerRight 4 i j) h)) F T frame
  refine ⟨frame.1.1.2.2.2 _ _ _ ⟨b,g,D.treeAll i j⟩,?_⟩
  intro e s l
  have m := (TOP2.mapsTo_iff _ _ _).mp l.1
  have rule := (frame.2.2 s m).2.2.2.2 _ _ _ ⟨b,g,D.treeAll i j⟩
  apply rule.trans
  constructor
  · intro hit x
    obtain ⟨t,u⟩ := D.listed A x₀ n ((D.names A x₀).put e i x)
    exact (k _ _ u).mp (hit t ⟨(TOP2.mapsTo_iff _ _ _).mp u.1,l.off x u⟩)
  rintro hit t ⟨ok,off⟩
  obtain ⟨x,v⟩ := l.update hi ((TOP2.mapsTo_iff _ _ _).mpr ok) off
  exact (k _ _ v).mpr (hit x)

theorem correct (w : WF p) : D.Correct A x₀ p := by
  apply onFormula _ (D.correctDef A x₀) _ _ _ _ _ w
  · exact fun a b => (D.equalAt A x₀ a b).correct
  · exact fun a b => (D.memberAt A x₀ a b).correct
  · exact fun _ _ h => (D.negativeAt A x₀ h).correct
  · exact fun _ _ _ _ h k => (D.implicationAt A x₀ h k).correct
  exact fun i _ _ h => (D.everyAt A x₀ i h).correct

#print axioms correct
end LTF.CHOICE.TapeModel.Data
