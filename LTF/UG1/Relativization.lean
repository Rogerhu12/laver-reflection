import LTF.UG1.RelAgreement
import LTF.UG1.Levels
import LTF.C.FastAlpha

/-! G06 assembly at B's exact elementarity formula. The remaining inputs
concern the image of a rank, Tarski sets for a given language, and
relativization at the two levels. The latter two have no map parameter. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

def natural := read (B.ArithGraph.natural (100 : Fin 101))
def language := read (B.EmbeddingFormula.language (100 : Fin 104) 101)
def left := read (B.EmbeddingFormula.tarski (100 : Fin 104) 30 101 102)
def right := read (B.EmbeddingFormula.tarski (100 : Fin 104) 91 101 103)
def small := conj language (conj left right)

def bigLanguage := read (B.EmbeddingFormula.language (70 : Fin 104) 71)
def bigLeft := read (B.EmbeddingFormula.tarski (70 : Fin 104) 84 71 72)
def bigRight := read (B.EmbeddingFormula.tarski (70 : Fin 104) 85 71 73)
def large := conj bigLanguage (conj bigLeft bigRight)
def comparisonData := conj (conj inside (all 37 (imp (mem 37 91) (mem 37 85))))
  (conj natural (conj (succAt 100 70) (conj small large)))

/-- G06a, estimated 800 lines before further subdivision. Transfer the
hierarchy through the given image of the ordinal and prove uniqueness. -/
abbrev StageImage := Rule restricted image
/-- G06b, estimated 1100 lines. Construct the two Tarski relations at
the supplied arity in the supplied language by recursion on codes. -/
abbrev Satisfaction := Rule (conj natural language) (ex 102 (ex 103 (conj left right)))
/-- G06c, estimated 950 lines. Induct in the small language and guard
each universal quantifier with membership in the distinguished set. -/
abbrev Relativization := Rule comparisonData relative

def raw := read (B.EmbeddingFormula.agreement (53 : Fin 104) 100 30 91 101 102 103)
def result := conj language (conj left (conj right raw))
def answer := ex 101 (ex 102 (ex 103 result))
def ambient := conj bigLanguage (conj bigLeft (conj bigRight ambientAgreement))

private def targetContained : Rule restricted (imp image
    (all 37 (imp (mem 37 91) (mem 37 85)))) := by
  let Γ := [image,restricted]
  have h : Seq Γ restricted := Seq.top.weak
  have r := h.first.first.second.first
  let rank := ((conj OpenB.high OpenB.targetStage).change 2 83).change 4 85
  have u : Seq Γ (imp rank (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree (Tree.generalize 2 (Tree.generalize 4 OpenB.transitiveTarget))).inst 83
      (by decide)).inst 85 (by decide)
  have p : Seq Γ rank :=
    convert (Seq.pair r.second.first r.second.second.second.second.second) (by decide +kernel)
  have a : Seq Γ (imp (mem 91 85) (all 41 (imp (mem 41 91) (mem 41 85)))) :=
    (u.mp p).inst 91 (by decide)
  have v : Seq Γ (all 36 (all 37 (imp (query 86 36 37) (mem 37 85)))) :=
    convert h.first.first.second.second.first.first.second (by decide)
  have w : Seq Γ (imp image (mem 91 85)) := (v.inst 30 (by decide)).inst 91 (by decide)
  have t : Seq Γ (all 37 (imp (mem 37 91) (mem 37 85))) :=
    Alpha.convert (a.mp (w.mp Seq.top)) (by decide)
  exact t.intro.intro.proof

private def bigNatural := read (B.ArithGraph.natural (70 : Fin 101))

/-- Rename the arity together with the three witnesses before specializing.
This keeps the two Tarski clauses under their binders in one normalization. -/
private def suppliedOriginal :=
  conj (read (B.EmbeddingFormula.mapsTo (86 : Fin 100) 84 85))
    (all 70 (imp bigNatural (Height.block [71,72,73] ambient)))

private theorem supplyNames : FastAlpha.agrees 256 original suppliedOriginal :=
  by decide +kernel

private def renameSupply : Rule original suppliedOriginal :=
  FastAlpha.convert 256 original suppliedOriginal supplyNames

def supply : Rule original (imp natural (imp (succAt 100 70)
    (Height.block [71,72,73] ambient))) := by
  let Γ := [succAt 100 70,natural,original]
  have h : Seq Γ original := Seq.top.weak.weak
  have s : Seq Γ (all 100 (imp natural (all 70 (imp (succAt 100 70) bigNatural)))) :=
    convert (Seq.mp.liftTree Induction.natStep) (by decide +kernel)
  have k : Seq Γ bigNatural := (s.spec.mp Seq.top.weak).spec.mp Seq.top
  have a : Seq Γ suppliedOriginal := (Seq.mp.liftTree renameSupply).mp h
  have b : Seq Γ (Height.block [71,72,73] ambient) :=
    a.second.spec.mp k
  exact b.intro.intro.intro.proof

/-- Use the original language at n, before increasing the arity. -/
private def getLanguage : Rule original (imp natural (ex 101 language)) := by
  let Γ := [natural,original]
  have h : Seq Γ original := Seq.top.weak
  have d : Seq Γ (ex 101 language) := by
    apply Seq.obtainEx (h.second.spec.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide)
    exact Seq.witness 101 Seq.top.first
  exact d.intro.intro.proof

def realize (truth : Satisfaction) : Rule original (imp natural
    (Height.block [101,102,103] small)) := by
  have a : Seq [natural,original] (ex 101 language) :=
    ((Seq.mp.liftTree getLanguage).mp Seq.top.weak).mp Seq.top
  have e : Seq [language,natural,original] (ex 102 (ex 103 (conj left right))) :=
    (Seq.mp.liftTree truth).mp (Seq.pair Seq.top.weak Seq.top)
  have z : Seq [natural,original] (Height.block [101,102,103] small) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide)
    apply Seq.obtainEx e _ (clearSlots (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide)
    exact Seq.witness 101 (Seq.witness 102 (Seq.witness 103 (Seq.pair Seq.top.weak.weak Seq.top)))
  exact z.intro.intro.proof

private def ctx := [small,ambient,succAt 100 70,natural,restricted]

private def compareAll (atStage : StageImage) (translate : Relativization) :
    Seq ctx answer := by
  have s : Seq ctx small := Seq.top
  have a : Seq ctx ambient := Seq.top.weak
  have i : Seq ctx (succAt 100 70) := Seq.top.weak.weak
  have n : Seq ctx natural := Seq.top.weak.weak.weak
  have h : Seq ctx restricted := Seq.top.weak.weak.weak.weak
  have j := (Seq.mp.liftTree atStage).mp h
  have v := (Seq.mp.liftTree contained).mp h.first
  have w := ((Seq.mp.liftTree targetContained).mp h).mp j
  have b : Seq ctx large := Seq.pair a.first (Seq.pair a.second.first a.second.second.first)
  have d : Seq ctx comparisonData := Seq.pair (Seq.pair v w) (Seq.pair n
    (Seq.pair i (Seq.pair s b)))
  have u := (Seq.mp.liftTree translate).mp d
  have l := (Seq.mp.liftTree restriction).mp h.second.second
  have m := ((Seq.mp.liftTree range).mp h).mp j
  have t : Seq ctx (Coordinate.total 86 84) :=
    convert h.first.first.second.second.first.first.first.second (by decide)
  have c : Seq ctx control := Seq.pair i (Seq.pair v (Seq.pair j
    (Seq.pair t (Seq.pair l m))))
  have q := (Seq.mp.liftTree compareTuples).mp (Seq.pair c (Seq.pair u a.second.second.second))
  have g : Seq ctx raw := convert q (by decide +kernel)
  exact Seq.witness 101 (Seq.witness 102 (Seq.witness 103
    (Seq.pair s.first (Seq.pair s.second.first (Seq.pair s.second.second g)))))

private def atLength (atStage : StageImage) (truth : Satisfaction)
    (translate : Relativization) : Rule restricted (imp natural (imp (succAt 100 70) answer)) := by
  let Γ := [succAt 100 70,natural,restricted]
  have h : Seq Γ restricted := Seq.top.weak.weak
  have p : Seq Γ original := h.first.first.second.second.first
  have s := ((Seq.mp.liftTree (realize truth)).mp p).mp Seq.top.weak
  have a := (((Seq.mp.liftTree supply).mp p).mp Seq.top.weak).mp Seq.top
  have x := Height.unpack [101,102,103] (compareAll atStage translate) (by decide +kernel)
  have y := Height.unpack [71,72,73] x.intro (by decide +kernel)
  exact ((y.intro.mp a).mp s).intro.intro.intro.proof

/-- Composition at the G06 type. Only the three displayed tree arguments
are open. In particular there is no hypothesis about agreement between
the truth graphs of the smaller structures. -/
def fromRelativization (atStage : StageImage) (truth : Satisfaction)
    (translate : Relativization) : Rule restricted elementarity := by
  have h : Seq [restricted] restricted := Seq.top
  have j := (Seq.mp.liftTree atStage).mp h
  have m := ((Seq.mp.liftTree range).mp h).mp j
  have f : Seq [restricted] (read (B.EmbeddingFormula.mapsTo (53 : Fin 100) 30 91)) :=
    convert m (by decide)
  have k := ((Seq.mp.liftTree (atLength atStage truth translate)).mp h).weak.mp Seq.top
  have e : Seq [natural,restricted] (ex 70 (succAt 100 70)) :=
    Alpha.convert ((Seq.mp.liftTree (Tree.generalize 60 Levels.successor)).inst 100
      (by decide)) (by decide)
  have z : Seq [natural,restricted] answer :=
    Seq.obtainEx e (k.weak.mp Seq.top) (clearSlots (by decide +kernel)) (by decide +kernel)
  have a := Seq.gen 100 z.intro (clearSlots (by decide +kernel))
  exact (Seq.pair f a).intro.proof

end LTF.UG1.Rel
