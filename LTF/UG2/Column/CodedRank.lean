/- Adapted for the G14 column construction from LTF/UG3/CodedRank.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Falls
import LTF.UG2.Column.Connectives

/-! The quantified decrease condition needs at most four assignment
coordinates simultaneously. Upon moving from b to a member x of b,
reuse the slot of b for the smaller ordinal. The same applies to the
old ordinal once its predecessor has been selected. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Three (Proves)
set_option maxRecDepth 8192

private def allIn (r x : Nat) := all 31 (imp (mem 31 r) (imp (mem 31 34) (mem x 31)))
private def someAt (r x : Nat) := within r 31 (conj (mem 31 34) (mem x 31))
private def full (r : Nat) := all 31 (imp (mem 31 r) (imp (mem 31 34)
  (all 32 (imp (mem 32 r) (imp (mem 32 31) (allIn r 32))))))
def checkAt (r x y : Nat) := within r 34 (conj (mem 34 31)
  (conj (allIn r x) (conj (someAt r y) (imp (allIn r y) (full r)))))
private def subAt (r : Nat) := all 31 (imp (mem 31 r) (imp (mem 31 34) (mem 31 32)))
private def child (r : Nat) := within r 33 (conj (mem 33 32)
  (within r 32 (conj (checkAt r 33 32) (subAt r))))
private def stepAt (r : Nat) := all 32 (imp (mem 32 r)
  (all 33 (imp (mem 33 r) (imp (checkAt r 32 33)
    (all 34 (imp (mem 34 r) (imp (mem 34 33) (child r))))))))

private theorem n31 : Three.Name 31 := by unfold Three.Name; decide
private theorem n32 : Three.Name 32 := by unfold Three.Name; decide
private theorem n33 : Three.Name 33 := by unfold Three.Name; decide
private theorem n34 : Three.Name 34 := by unfold Three.Name; decide

private def every32 : Proves (allIn 3 32) (allIn 4 32) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 34 n31 n34) (Three.atom 32 31 n32 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def some32 : Proves (someAt 3 32) (someAt 4 32) :=
  Three.choose 31 n31 (Three.andBoth (Three.atom 31 34 n31 n34) (Three.atom 32 31 n32 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def every33 : Proves (allIn 3 33) (allIn 4 33) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 34 n31 n34) (Three.atom 33 31 n33 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def some33 : Proves (someAt 3 33) (someAt 4 33) :=
  Three.choose 31 n31 (Three.andBoth (Three.atom 31 34 n31 n34) (Three.atom 33 31 n33 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def uniformCode : Proves (full 3) (full 4) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 34 n31 n34) (Three.bind 32 n32
    (Three.combine (Three.atom 32 31 n32 n31) every32 (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

def read32 : Proves (checkAt 3 32 33) (checkAt 4 32 33) := by
  have a := Three.combine every33 uniformCode (by repeat' first | decide | constructor)
  have b := Three.andBoth some33 a (by repeat' first | decide | constructor)
  have c := Three.andBoth every32 b (by repeat' first | decide | constructor)
  have d := Three.andBoth (Three.atom 34 31 n34 n31) c (by repeat' first | decide | constructor)
  exact Three.choose 34 n34 d (by repeat' first | decide | constructor)

private def read33 : Proves (checkAt 3 33 32) (checkAt 4 33 32) := by
  have a := Three.combine every32 uniformCode (by repeat' first | decide | constructor)
  have b := Three.andBoth some32 a (by repeat' first | decide | constructor)
  have c := Three.andBoth every33 b (by repeat' first | decide | constructor)
  have d := Three.andBoth (Three.atom 34 31 n34 n31) c (by repeat' first | decide | constructor)
  exact Three.choose 34 n34 d (by repeat' first | decide | constructor)

private def subCode : Proves (subAt 3) (subAt 4) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 34 n31 n34) (Three.atom 31 32 n31 n32)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def childCode : Proves (child 3) (child 4) := by
  have a := Three.andBoth read33 subCode (by repeat' first | decide | constructor)
  have b := Three.choose 32 n32 a (by repeat' first | decide | constructor)
  have c := Three.andBoth (Three.atom 33 32 n33 n32) b (by repeat' first | decide | constructor)
  exact Three.choose 33 n33 c (by repeat' first | decide | constructor)

private def stepCode : Proves (stepAt 3) (stepAt 4) := by
  have a := Three.combine (Three.atom 34 33 n34 n33) childCode (by repeat' first | decide | constructor)
  have b := Three.bind 34 n34 a (by repeat' first | decide | constructor)
  have c := Three.combine read32 b (by repeat' first | decide | constructor)
  have d := Three.bind 33 n33 c (by repeat' first | decide | constructor)
  exact Three.bind 32 n32 d (by repeat' first | decide | constructor)

private def hyp := conj OpenB.elementary Three.pairs

private def rawRead : Rule hyp (imp (reads 3 31 32 33) (reads 4 41 42 43)) := by
  have h : Seq [hyp] hyp := Seq.top
  have a := ((Seq.mp.liftTree (Three.transfer read32 (by repeat' first | decide | constructor))).mp h).first
  have v : Seq [hyp] (imp (reads 3 31 32 33) (reads 4 41 42 43)) :=
    (Seq.mp.liftTree (Alpha.sound 70 _ _ (by decide +kernel))).mp a
  exact v.intro.proof

private def rawStep : Rule hyp (imp (falls 3 31) (falls 4 41)) := by
  have h : Seq [hyp] hyp := Seq.top
  have a := ((Seq.mp.liftTree (Three.transfer stepCode (by repeat' first | decide | constructor))).mp h).first
  have v : Seq [hyp] (imp (falls 3 31) (falls 4 41)) :=
    (Seq.mp.liftTree (Alpha.sound 90 _ _ (by decide +kernel))).mp a
  exact v.intro.proof

def applyRecord : Rule (conj OpenB.elementary Three.pairs)
    (imp (record 3 31 32 33) (record 4 41 42 43)) := by
  let Γ := [record 3 31 32 33,hyp]
  have h : Seq Γ hyp := Seq.top.weak
  have r : Seq Γ (record 3 31 32 33) := Seq.top
  have a := ((Seq.mp.liftTree rawRead).mp h).mp r.first
  have b := ((Seq.mp.liftTree rawStep).mp h).mp r.second
  exact (Seq.pair a b).intro.intro.proof

end LTF.UG2.Column.Projection
