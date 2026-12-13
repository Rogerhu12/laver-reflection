/- Adapted for the G14 column construction from LTF/UG3/CofinalTruth.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Canonical
import LTF.UG2.Column.Connectives
import LTF.UG2.Column.LimitTruth

/-! Transfer the existence of a higher transitive set of transitive
    sets with no largest element. The four assignment coordinates may
    all initially contain the same parameter. -/
namespace LTF.UG2.Column.Cofinal
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Three (Name Proves isTrans hereditary ordinalIn)
open EntryCanon (query)
set_option maxRecDepth 8192

private def trans31 : Proves (isTrans 3 31) (isTrans 4 31) := by
  have a := Three.atom 32 31 (by unfold Name; decide) (by unfold Name; decide)
  have b := Three.atom 33 32 (by unfold Name; decide) (by unfold Name; decide)
  have c := Three.atom 33 31 (by unfold Name; decide) (by unfold Name; decide)
  have u := Three.combine b c (by constructor <;> decide)
  have f := Three.bind 33 (by unfold Name; decide) u (by constructor <;> decide)
  have g := Three.combine a f (by constructor <;> decide)
  exact Three.bind 32 (by unfold Name; decide) g (by constructor <;> decide)

private def trans34 : Proves (isTrans 3 34) (isTrans 4 34) := by
  have a := Three.atom 32 34 (by unfold Name; decide) (by unfold Name; decide)
  have b := Three.atom 33 32 (by unfold Name; decide) (by unfold Name; decide)
  have c := Three.atom 33 34 (by unfold Name; decide) (by unfold Name; decide)
  have u := Three.combine b c (by constructor <;> decide)
  have f := Three.bind 33 (by unfold Name; decide) u (by constructor <;> decide)
  have g := Three.combine a f (by constructor <;> decide)
  exact Three.bind 32 (by unfold Name; decide) g (by constructor <;> decide)

private def ordinal31 : Proves (ordinalIn 3 31) (ordinalIn 4 31) := by
  have a := Three.atom 34 31 (by unfold Name; decide) (by unfold Name; decide)
  have b := Three.combine a trans34 (by constructor <;> decide)
  have c := Three.bind 34 (by unfold Name; decide) b (by constructor <;> decide)
  exact Three.andBoth trans31 c (by repeat' first | decide | constructor)

private def step31 : Proves (stepIn 3 31) (stepIn 4 31) := by
  have a := Three.atom 34 31 (by unfold Name; decide) (by unfold Name; decide)
  have b := Three.atom 33 34 (by unfold Name; decide) (by unfold Name; decide)
  have c := Three.atom 33 31 (by unfold Name; decide) (by unfold Name; decide)
  have j := Three.andBoth a b (by repeat' first | decide | constructor)
  have e := Three.choose 34 (by unfold Name; decide) j (by repeat' first | decide | constructor)
  have f := Three.combine c e (by constructor <;> decide)
  exact Three.bind 33 (by unfold Name; decide) f (by constructor <;> decide)

def fragment : Proves (sentence 3 32) (sentence 4 32) := by
  have a := Three.atom 32 31 (by unfold Name; decide) (by unfold Name; decide)
  have b := Three.andBoth ordinal31 step31 (by repeat' first | decide | constructor)
  have c := Three.andBoth a b (by repeat' first | decide | constructor)
  exact Three.choose 31 (by unfold Name; decide) c (by repeat' first | decide | constructor)

private def kernel : Rule OpenB.elementary
    (imp Three.pairs (iff (sentence 3 32) (sentence 4 42))) := by
  have h := Three.transfer fragment (by constructor <;> decide)
  let Γ := [Three.pairs,OpenB.elementary]
  have a : Seq Γ (iff (sentence 3 32) (sentence 4 42)) :=
    (Seq.mp.liftTree h).mp (Seq.pair Seq.top.weak Seq.top)
  exact a.intro.intro.proof

def agreement (g d r : Nat) := imp (query g 102 102)
  (imp (sentence r 102) (sentence d 102))

private def diagonal : Rule OpenB.elementary (agreement 5 3 4) := by
  let p := query 5 102 102
  let Γ := [p,OpenB.elementary]
  let q := conj p (conj p (conj p p))
  have a : Seq Γ p := Seq.top
  have f : Seq Γ (imp Three.pairs (iff (sentence 3 32) (sentence 4 42))) :=
    (Seq.mp.liftTree kernel).mp Seq.top.weak
  have b := Seq.gen 44 f (LTF.U1.Junk.clearSlots (by decide +kernel))
  have c := Seq.gen 43 b (LTF.U1.Junk.clearSlots (by decide +kernel))
  have d := Seq.gen 42 c (LTF.U1.Junk.clearSlots (by decide +kernel))
  have e := Seq.gen 41 d (LTF.U1.Junk.clearSlots (by decide +kernel))
  have g := Seq.gen 34 e (LTF.U1.Junk.clearSlots (by decide +kernel))
  have j := Seq.gen 33 g (LTF.U1.Junk.clearSlots (by decide +kernel))
  have k := Seq.gen 32 j (LTF.U1.Junk.clearSlots (by decide +kernel))
  have l := Seq.gen 31 k (LTF.U1.Junk.clearSlots (by decide +kernel))
  have v : Seq Γ (imp q (iff (sentence 3 102) (sentence 4 102))) :=
    (((((((l.inst 102 (by decide)).inst 102 (by decide)).inst 102 (by decide)).inst
      102 (by decide)).inst 102 (by decide)).inst 102 (by decide)).inst 102
      (by decide)).inst 102 (by decide)
  exact (v.mp (Seq.pair a (Seq.pair a (Seq.pair a a)))).second.intro.intro.proof

private def named := ((OpenB.elementary.change 5 92).change 4 91).change 3 30

private def specialize : Rule named (agreement 92 30 91) := by
  have h : Seq [] (imp named (agreement 92 30 91)) :=
    (((Seq.mp.liftTree (.generalize 5 (.generalize 4 (.generalize 3 diagonal)))).inst
      92 (by decide +kernel)).inst 91 (by decide +kernel)).inst 30 (by decide +kernel)
  exact h.proof

set_option maxHeartbeats 12000000 in
def comparison : Rule Geometry.inclusion (agreement 92 30 91) :=
  cut (Canonical.verified Geometry.inclusion named
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) specialize

end LTF.UG2.Column.Cofinal
