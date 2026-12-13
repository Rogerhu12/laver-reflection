import LTF.UG2.Arity.Relativization

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelInduction.lean. -/
/-! Internal structural induction for G06c. Separate those codes which
admit one larger formula working simultaneously for both structures.
The minimality test is precisely B.EmbeddingFormula.language. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace RelSyntax

def tag (k p a : Nat) := ex 15 (conj (SyntaxTags.label k) (op p 15 a))
def binary (k p a b : Nat) := ex 14 (conj (op 14 a b) (tag k p 14))
def atom (n : Nat) := conj (mem 54 n) (conj (mem 55 n)
  (imp (neg (binary 0 56 54 55)) (binary 1 56 54 55)))
def denial (f : Nat) := conj (mem 54 f) (tag 2 56 54)
def arrow (f : Nat) := conj (mem 54 f) (conj (mem 55 f) (binary 3 56 54 55))
def universal (n f : Nat) := conj (mem 54 n) (conj (mem 55 f) (binary 4 56 54 55))
def three (p : Formula) := all 54 (all 55 (all 56 p))
def grammar (n f : Nat) :=
  conj (three (imp (atom n) (mem 56 f)))
  (conj (all 54 (all 56 (imp (denial f) (mem 56 f))))
  (conj (three (imp (arrow f) (mem 56 f)))
        (three (imp (universal n f) (mem 56 f)))))

def represents (p q : Nat) := ((codeReads.change 106 p).change 107 q)
def good (p : Nat) := ex 107 (represents p 107)
def step (p : Formula) := imp comparisonData (imp p (good 56))

/-- G06c estimates are 180 lines for both atoms, 110 for negation,
150 for implication and 400 for the guarded quantifier. -/
abbrev Atom := Tree (step (atom 100))
abbrev Negation := Tree (step (conj (denial 101) (good 54)))
abbrev Implication := Tree (step (conj (arrow 101) (conj (good 54) (good 55))))
abbrev Universal := Tree (step (conj (universal 100 101) (good 55)))

private def lawAt (i : Nat) := iff (mem i 90) (conj (mem i 101) (good i))
private def law := all 0 (lawAt 0)
private def ctx := [law,comparisonData]
private def dataHere : Seq ctx comparisonData := Seq.top.weak
private def lawHere : Seq ctx law := Seq.top

private def separate : Tree (ex 90 law) := by
  let p := good 0
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have b : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 101) (good 0))))) := a.inst 101 (by decide)
  exact (convert b (q := ex 90 law) (by decide +kernel)).proof

def grammarSmall : Rule language (grammar 100 101) := by
  have h : Seq [language] language := Seq.top
  have g : Seq [language] (grammar 100 101) := convert h.first (by decide +kernel)
  exact g.intro.proof

def grammarBig : Rule bigLanguage (grammar 70 71) := by
  have h : Seq [bigLanguage] bigLanguage := Seq.top
  have g : Seq [bigLanguage] (grammar 70 71) := convert h.first (by decide +kernel)
  exact g.intro.proof

private def forms : Seq ctx (grammar 100 101) :=
  (Seq.mp.liftTree grammarSmall).mp dataHere.second.second.second.first.first
private def firstChild : Seq ctx (lawAt 54) := lawHere.inst 54 (by decide)
private def secondChild : Seq ctx (lawAt 55) := lawHere.inst 55 (by decide)
private def parentCode : Seq ctx (lawAt 56) := lawHere.inst 56 (by decide)

private def threeNames {p : Formula} (a : Seq ctx p) : Seq ctx (three p) :=
  Seq.gen 54 (Seq.gen 55 (Seq.gen 56 a (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def atoms (base : Atom) : Seq ctx (three (imp (atom 100) (mem 56 90))) := by
  have a := forms.first.spec.spec.spec.weak.mp Seq.top
  have b := ((Seq.mp.liftTree base).mp dataHere).weak.mp Seq.top
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair a b)))

private def negatives (stepNeg : Negation) :
    Seq ctx (all 54 (all 56 (imp (denial 90) (mem 56 90)))) := by
  have h : Seq (denial 90::ctx) (denial 90) := Seq.top
  have e := firstChild.first.weak.mp h.first
  have d := Seq.pair e.first h.second
  have m := forms.second.first.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepNeg).mp dataHere).weak.mp (Seq.pair d e.second)
  have z := parentCode.second.weak.mp (Seq.pair m k)
  exact Seq.gen 54 (Seq.gen 56 z.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))

private def implications (stepImp : Implication) :
    Seq ctx (three (imp (arrow 90) (mem 56 90))) := by
  have h : Seq (arrow 90::ctx) (arrow 90) := Seq.top
  have e := firstChild.first.weak.mp h.first
  have f := secondChild.first.weak.mp h.second.first
  have d := Seq.pair e.first (Seq.pair f.first h.second.second)
  have m := forms.second.second.first.spec.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepImp).mp dataHere).weak.mp
    (Seq.pair d (Seq.pair e.second f.second))
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair m k)))

private def binders (stepAll : Universal) :
    Seq ctx (three (imp (universal 100 90) (mem 56 90))) := by
  have h : Seq (universal 100 90::ctx) (universal 100 90) := Seq.top
  have e := secondChild.first.weak.mp h.second.first
  have d := Seq.pair h.first (Seq.pair e.first h.second.second)
  have m := forms.second.second.second.spec.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepAll).mp dataHere).weak.mp (Seq.pair d e.second)
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair m k)))

private def minimal : Rule language (imp (grammar 100 90)
    (all 106 (imp (mem 106 101) (mem 106 90)))) := by
  have h : Seq [language] language := Seq.top
  have f : Seq [language] (all 90 (imp (grammar 100 90)
      (all 106 (imp (mem 106 101) (mem 106 90))))) :=
    convert h.second (by decide +kernel)
  exact f.spec.intro.proof

def inductionRule (base : Atom) (n : Negation) (i : Implication) (q : Universal) :
    Relativization := by
  have g : Seq ctx (grammar 100 90) := Seq.pair (atoms base)
    (Seq.pair (negatives n) (Seq.pair (implications i) (binders q)))
  have u := ((Seq.mp.liftTree minimal).mp dataHere.second.second.second.first.first).mp g
  have e : Seq ctx (lawAt 106) := lawHere.inst 106 (by decide)
  have d : Seq ctx relative := Seq.gen 106 (Seq.intro
    (e.first.weak.mp (u.spec.weak.mp Seq.top)).second) (clearSlots (by decide +kernel))
  have a : Seq [comparisonData] relative :=
    Seq.obtainEx (Seq.mp.liftTree separate) d (clearSlots (by decide +kernel)) (by decide)
  exact a.intro.proof

end RelSyntax
end LTF.UG2.Arity
