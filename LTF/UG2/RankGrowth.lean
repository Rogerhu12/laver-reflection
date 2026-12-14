import LTF.UG2.FiveValues
import LTF.C.FastAlpha
import LTF.UG2.Descending

/-! The expansion of every level follows by a first-counterexample
argument. A predecessor B of A covers the test set as a subset and
satisfies P(B) ⊆ A. It suffices to transfer that last assertion. -/
namespace LTF.UG2.RankGrowth
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
open Descent (edge)
open Agreement (level grows)
open Relation (fresh)
open TransferImage (value)

set_option maxRecDepth 8192

def below (x y : Nat) := all 76 (imp (mem 76 x) (mem 76 y))
def cover (b a : Nat) := all 77 (imp (below 77 b) (mem 77 a))
def transport := all 75 (all 81 (all 78 (all 84
  (imp (edge 73 75 78) (imp (edge 73 81 84) (imp (cover 75 81) (cover 78 84)))))))
def step := conj (level 75) (conj (mem 75 81) (conj (below 74 75) (cover 75 81)))
def links := all 81 (imp (level 81) (all 74 (imp (mem 74 81) (ex 75 step))))
def growsAt (x y : Nat) := conj (edge 73 x y) (all 87 (imp (mem 87 x) (mem 87 y)))
def bad (x : Fin 140) := conj (level x) (neg (ex 84 (growsAt x 84)))
def smaller := all 75 (imp (mem 75 81) (neg (bad 75)))
def minimal := conj (conj (mem 81 D) (bad 81)) smaller
def possible := ex 81 (conj (mem 81 D) (bad 81))

/- Keep each syntactic computation in a separate declaration. The
minimum proof and its universal instance remain executable trees. -/
private def badMatrix := bad 0

private theorem badMatrixSpace : 7 < badMatrix.subset := by
  decide +kernel

private theorem badMatrixOne : badMatrix.occurs 1 = false := by
  decide +kernel

private theorem badMatrixTwo : badMatrix.occurs 2 = false := by
  decide +kernel

private theorem badMatrixAtOne : badMatrix.allowed 0 1 = true := by
  decide +kernel

private theorem badMatrixAtTwo : badMatrix.allowed 0 2 = true := by
  decide +kernel

private theorem badMatrixNames : badMatrix.Names :=
  ⟨badMatrixSpace,badMatrixOne,badMatrixTwo,badMatrixAtOne,badMatrixAtTwo⟩

private def minimumBody := imp (transitive badMatrix.domain)
  (imp badMatrix.inhabited badMatrix.firstIn)

private def minimumUniversal := all badMatrix.domain minimumBody

private def minimumClosed : Tree (closed minimumUniversal) :=
  transitiveMinimumProof badMatrix badMatrixNames

private def minimumUnbound : Tree minimumUniversal :=
  Tree.omitBind minimumUniversal minimumUniversal.bound minimumClosed

private theorem minimumSafe : minimumBody.allowed badMatrix.domain D = true := by
  decide +kernel

private def minimumInstance : Tree (minimumBody.change badMatrix.domain D) :=
  (Seq.inst (Γ := []) (i := badMatrix.domain) (p := minimumBody)
    ⟨minimumUnbound⟩ D minimumSafe).proof

private def minimumAtD := imp (transitive D)
  (imp (ex 0 (conj (mem 0 D) (bad 0)))
    (ex 1 (conj (conj (mem 1 D) (bad 1))
      (all 2 (imp (mem 2 1) (neg (bad 2)))))))

private theorem minimumInstanceFormula :
    minimumBody.change badMatrix.domain D = minimumAtD := by
  decide +kernel

private def minimumAtDProof : Tree minimumAtD :=
  Eq.mp (congrArg Tree minimumInstanceFormula) minimumInstance

private def firstBadFormula := imp (transitive D) (imp possible (ex 81 minimal))
private def minimumAlphaBound := max minimumAtD.bound firstBadFormula.bound

private theorem minimumAlphaLeft : minimumAtD.bound ≤ minimumAlphaBound :=
  Nat.le_max_left _ _

private theorem minimumAlphaRight : firstBadFormula.bound ≤ minimumAlphaBound :=
  Nat.le_max_right _ _

private theorem minimumAlphaNorm :
    FastAlpha.norm minimumAlphaBound id minimumAtD =
      FastAlpha.norm minimumAlphaBound id firstBadFormula := by
  decide +kernel

private theorem minimumAlphaAgrees :
    FastAlpha.agrees minimumAlphaBound minimumAtD firstBadFormula :=
  ⟨minimumAlphaLeft,minimumAlphaRight,minimumAlphaNorm⟩

private def minimumRename : Tree (imp minimumAtD firstBadFormula) :=
  FastAlpha.convert minimumAlphaBound minimumAtD firstBadFormula minimumAlphaAgrees

private def firstBad : Rule (transitive D) (imp possible (ex 81 minimal)) :=
  Tree.mp minimumRename minimumAtDProof

def data := conj Agreement.total (conj links transport)
private def assumptions := conj (edge 73 81 84) (conj minimal data)
private def ctx := [step,mem 74 81,assumptions]

private def decrease : Seq ctx (mem 74 84) := by
  have h : Seq ctx assumptions := Seq.top.weak.weak
  have w : Seq ctx step := Seq.top
  have t := h.second.first.second.spec.mp w.second.first
  have e : Seq ctx (ex 84 (growsAt 75 84)) :=
    Seq.raa (Seq.pair w.first.weak Seq.top) t.weak
  have f : Seq ctx (ex 78 (growsAt 75 78)) := Alpha.convert e (by decide +kernel)
  apply Seq.obtainEx f _ (fresh (by decide +kernel)) (by decide +kernel)
  have g : Seq (growsAt 75 78::ctx) (growsAt 75 78) := Seq.top
  have a := h.second.second.second.second.spec.spec.spec.spec
  have r := ((a.weak.mp g.first).mp h.first.weak).mp w.second.second.second.weak
  have z : Seq (growsAt 75 78::ctx) (imp (below 74 78) (mem 74 84)) :=
    r.inst 74 (by decide +kernel)
  have b : Seq (growsAt 75 78::ctx) (imp (mem 76 75) (mem 76 78)) :=
    g.second.inst 76 (by decide +kernel)
  exact z.mp (Seq.gen 76 (Seq.intro
    (b.weak.mp (w.second.second.first.spec.weak.weak.mp Seq.top))) (fresh (by decide +kernel)))

private def close : Rule assumptions grows := by
  have h : Seq [assumptions] assumptions := Seq.top
  have k := h.second.second.second.first.spec.mp h.second.first.first.second.first
  have m := Seq.obtainEx (k.spec.weak.mp Seq.top) decrease (fresh (by decide +kernel)) (by decide +kernel)
  have d := Seq.gen 74 m.intro (fresh (by decide +kernel))
  have t : Seq [assumptions] (all 87 (imp (mem 87 81) (mem 87 84))) :=
    Alpha.convert d (by decide +kernel)
  exact (Seq.pair h.first t).intro.proof

private def impossible : Rule data (neg (ex 81 minimal)) := by
  have h : Seq [minimal,data] data := Seq.top.weak
  have a : Seq [minimal,data] minimal := Seq.top
  have z : Seq [minimal,data] (imp (mem 81 D) (ex 85 (value 81 85))) :=
    h.first.inst 81 (by decide +kernel)
  have v : Seq [minimal,data] (ex 84 (value 81 84)) := Alpha.convert (z.mp a.first.first) (by decide +kernel)
  have g : Seq [minimal,data] (ex 84 grows) := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq [value 81 84,minimal,data] (value 81 84) := Seq.top
    exact Seq.witness 84 ((Seq.mp.liftTree close).mp
      (Seq.pair r.second.first (Seq.pair a.weak h.weak)))
  have t := Seq.deny g a.first.second.second
  have m := Seq.gen 81 t (fresh (by decide +kernel))
  exact (Seq.deny m.weak Seq.top).intro.proof

private def overall := conj data (conj (transitive D) Aperture.levels)

private def allLevels : Rule overall Agreement.sites := by
  have h : Seq [level 81,overall] overall := Seq.top.weak
  have a := h.second.second.spec.mp Seq.top
  have j := (Seq.mp.liftTree firstBad).mp h.second.first
  have n := (Seq.mp.liftTree impossible).mp h.first
  have d : Seq [level 81,overall] (ex 84 grows) := by
    have w : Seq [neg (ex 84 grows),level 81,overall] possible :=
      Seq.witness 81 (Seq.pair a.first.weak (Seq.pair Seq.top.weak Seq.top))
    exact Seq.raa (j.weak.mp w) n.weak
  have z := Seq.pair a.first (Seq.pair a.second.first (Seq.pair a.second.second d))
  exact (Seq.gen 81 z.intro (fresh (by decide +kernel))).intro.proof

def derive : Rule (conj layered (conj Agreement.total transport)) Agreement.sites := by
  let p := conj layered (conj Agreement.total transport)
  have h : Seq [p] p := Seq.top
  have a := (Seq.mp.liftTree Descending.links).mp h.first
  have b := (Seq.mp.liftTree Aperture.trans).mp h.first
  have c := (Seq.mp.liftTree Aperture.basics).mp h.first
  have t : Seq [p] (transitive D) := Alpha.convert b (by decide +kernel)
  have d : Seq [p] data := Seq.pair h.second.first (Seq.pair a h.second.second)
  exact ((Seq.mp.liftTree allLevels).mp (Seq.pair d (Seq.pair t c))).intro.proof

end LTF.UG2.RankGrowth
