import LTF.GROWTH.Witness.Induction
import LTF.TOPQUOT.DigitInduction

/-! Both the well-foundedness test and the final omega predicate
pull back through the fixed presentations. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}
open LTF.B.ArithGraph (InOmega)
open LTF.DESCENT (World wfNumeral)

private theorem negWell {X : Type} (w : World M X) :
    w.Represented (fun x => ¬ LTF.G.W w.mem x) := by
  let t := (TOPQUOT.Well.good (m := 1) 0).neg
  refine ⟨num t.code.body.code,num 0,num 0,wfNumeral _,?_⟩
  intro x
  rw [World.atSlot,w.standard,w.changeAt]
  exact t.eval X w.mem _

private theorem negNatural {X : Type} (w : World M X) :
    w.Represented (fun x => ¬ InOmega w.mem x) := by
  let t := (TOPQUOT.natTest (n := 1) 0).neg
  refine ⟨num t.code.body.code,num 0,num 0,wfNumeral _,?_⟩
  intro x
  rw [World.atSlot,w.standard,w.changeAt]
  exact t.eval X w.mem _

namespace Book
variable (B : Book D G r) (L : Kit D.raw)

include B in
theorem inputRetained : L.Retained source := by
  let P := fun y => LTF.G.W L.outer.mem (L.base.cls y)
  have cut : LTF.G.Slice D.raw.mem (fun y => ¬ P y) :=
    L.slices _ ((TOPQUOT.merged D.raw L.base).pull (negWell L.outer))
  exact B.inputInduction (P := P) cut (L.zeroRetained B.arith)
    (fun _ hi _ ih => L.succRetained B.arith hi ih)

theorem inputDigit : L.Digit B.arith source := by
  have good := B.inputRetained L
  refine ⟨B.input,good,?_⟩
  let P := fun y => InOmega L.world.mem (L.point y)
  have cut : LTF.G.Slice D.raw.mem (fun y => ¬ P y) :=
    L.slices _ ((TOPQUOT.merged D.raw L.base).pull (L.data.view.pull (negNatural L.world)))
  exact B.inputInduction (P := P) cut (L.digitZero B.arith).2.2
    (fun i hi h ih => (L.digitSucc B.arith (i := i) ⟨hi,L.retainedOf good h,ih⟩).2.2)

theorem limitRead (h : L.Digit B.arith i) :
    L.world.mem (L.label i) (L.row (D.cls limit)) ↔ D.R i limit := by
  rw [show L.row (D.cls limit) = TOPQUOT.Well.Data.keep L.cuts (L.outer.read limit) from rfl,
    L.data.through,L.asLabel h.2.1,L.rawMem]
  constructor
  · rintro ⟨j,m,e⟩
    have eq := L.reflectEq B.arith (B.range m) h.1 e
    exact (D.congr eq (D.equiv.refl limit)).mp m
  exact fun m => ⟨i,m,rfl⟩

theorem bounded (h : L.Digit B.arith i) : D.R i limit := by
  let P := fun z => L.world.mem z (L.row (D.cls limit))
  have cut : LTF.G.Slice L.world.mem P := L.ambient.cut _ (L.world.memberTest _)
  have zero : P (L.label origin) := (B.limitRead L (L.digitZero B.arith)).mpr B.base
  apply (B.limitRead L h).mp
  refine L.digitInd B.arith (P := P) cut zero ?_ h.2.2
  intro j hj z
  exact (B.limitRead L (L.digitSucc B.arith hj)).mpr (B.step ((B.limitRead L hj).mp z))

end Book
#print axioms Book.inputDigit
#print axioms Book.bounded
end LTF.GROWTH.Witness
