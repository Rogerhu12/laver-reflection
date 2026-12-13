import LTF.UG2.Arity.RelFixed

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelComparison.lean. -/
/-! One internal induction covers both comparison of two steps and
agreement of a fixed pair. For an old formula, the input implication
is used covariantly on the right and contravariantly on the left. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Truth
open RelSyntax (grammar grammarSmall atom denial arrow universal three)

def valid := Tuple.maps 47 100 30
def carries (x y p : Nat) := all 47 (imp valid (imp (query x p 47) (query y p 47)))
def allCarry (x y : Nat) := all 56 (imp (mem 56 101) (carries x y 56))
def link (a b c x y z i : Nat) :=
  imp (carries c z i) (conj (carries a x i) (carries y b i))
def compareAt (a b c x y z : Nat) := conj language (conj (step a b c)
  (conj (step x y z) (all 54 (link a b c x y z 54))))

namespace Compare
def input := compareAt 86 87 88 89 90 91
def result := allCarry 88 91
def good (i : Nat) := carries 88 91 i
def caseOf (p : Formula) := imp input (imp p (good 56))

abbrev Atom := Tree (caseOf (atom 100))
abbrev Negation := Tree (caseOf (conj (denial 101) (good 54)))
abbrev Implication := Tree (caseOf (conj (arrow 101) (conj (good 54) (good 55))))
abbrev Universal := Tree (caseOf (conj (universal 100 101) (good 55)))

private def lawAt (i : Nat) := iff (mem i 93) (conj (mem i 101) (good i))
private def law := all 0 (lawAt 0)
private def ctx := [law,input]
private def dataHere : Seq ctx input := Seq.top.weak
private def lawHere : Seq ctx law := Seq.top

private def separate : Tree (ex 93 law) := by
  let p := good 0
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have b : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 101) (good 0))))) := a.inst 101 (by decide)
  exact (convert b (q := ex 93 law) (by decide +kernel)).proof

private def forms : Seq ctx (grammar 100 101) :=
  (Seq.mp.liftTree grammarSmall).mp dataHere.first
private def firstChild : Seq ctx (lawAt 54) := lawHere.inst 54 (by decide)
private def secondChild : Seq ctx (lawAt 55) := lawHere.inst 55 (by decide)
private def parentCode : Seq ctx (lawAt 56) := lawHere.inst 56 (by decide)

private def threeNames {p : Formula} (a : Seq ctx p) : Seq ctx (three p) :=
  Seq.gen 54 (Seq.gen 55 (Seq.gen 56 a (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def atoms (base : Atom) : Seq ctx (three (imp (atom 100) (mem 56 93))) := by
  have a := forms.first.spec.spec.spec.weak.mp Seq.top
  have b := ((Seq.mp.liftTree base).mp dataHere).weak.mp Seq.top
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair a b)))

private def negatives (stepNeg : Negation) :
    Seq ctx (all 54 (all 56 (imp (denial 93) (mem 56 93)))) := by
  have h : Seq (denial 93::ctx) (denial 93) := Seq.top
  have e := firstChild.first.weak.mp h.first
  have d := Seq.pair e.first h.second
  have m := forms.second.first.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepNeg).mp dataHere).weak.mp (Seq.pair d e.second)
  have z := parentCode.second.weak.mp (Seq.pair m k)
  exact Seq.gen 54 (Seq.gen 56 z.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))

private def implications (stepImp : Implication) :
    Seq ctx (three (imp (arrow 93) (mem 56 93))) := by
  have h : Seq (arrow 93::ctx) (arrow 93) := Seq.top
  have e := firstChild.first.weak.mp h.first
  have f := secondChild.first.weak.mp h.second.first
  have d := Seq.pair e.first (Seq.pair f.first h.second.second)
  have m := forms.second.second.first.spec.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepImp).mp dataHere).weak.mp
    (Seq.pair d (Seq.pair e.second f.second))
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair m k)))

private def binders (stepAll : Universal) :
    Seq ctx (three (imp (universal 100 93) (mem 56 93))) := by
  have h : Seq (universal 100 93::ctx) (universal 100 93) := Seq.top
  have e := secondChild.first.weak.mp h.second.first
  have d := Seq.pair h.first (Seq.pair e.first h.second.second)
  have m := forms.second.second.second.spec.spec.spec.weak.mp d
  have k := ((Seq.mp.liftTree stepAll).mp dataHere).weak.mp (Seq.pair d e.second)
  exact threeNames (Seq.intro (parentCode.second.weak.mp (Seq.pair m k)))

private def minimal : Rule language (imp (grammar 100 93)
    (all 56 (imp (mem 56 101) (mem 56 93)))) := by
  have h : Seq [language] language := Seq.top
  have f : Seq [language] (all 93 (imp (grammar 100 93)
      (all 56 (imp (mem 56 101) (mem 56 93))))) :=
    convert h.second (by decide +kernel)
  exact f.spec.intro.proof

def inductionRule (base : Atom) (n : Negation) (i : Implication) (q : Universal) :
    Rule input result := by
  have g : Seq ctx (grammar 100 93) := Seq.pair (atoms base)
    (Seq.pair (negatives n) (Seq.pair (implications i) (binders q)))
  have u := ((Seq.mp.liftTree minimal).mp dataHere.first).mp g
  have e : Seq ctx (lawAt 56) := lawHere.inst 56 (by decide)
  have d : Seq ctx result := Seq.gen 56 (Seq.intro
    (e.first.weak.mp (u.spec.weak.mp Seq.top)).second) (clearSlots (by decide +kernel))
  have a : Seq [input] result :=
    Seq.obtainEx (Seq.mp.liftTree separate) d (clearSlots (by decide +kernel)) (by decide)
  exact a.intro.proof

private def links {Γ : List Formula} (d : Seq Γ input) :
    Seq Γ (link 86 87 88 89 90 91 55) := d.second.second.second.inst 55 (by decide)

private def atomic : Atom := by
  let Γ := [query 88 56 47,valid,atom 100,input]
  have s : Seq Γ valid := Seq.top.weak
  have a : Seq Γ (atom 100) := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have x := h.second.first.second.spec.mp s
  have y := h.second.second.first.second.spec.mp s
  have r : Seq Γ (query 91 56 47) := by
    apply splitCase a.second.second
    · have e : Seq (RelSyntax.binary 0 56 54 55::Γ) (RelSyntax.indexed 100 0) :=
        Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top)
      exact (y.first.spec.spec.spec.weak.mp e).second.mp
        ((x.first.spec.spec.spec.weak.mp e).first.mp Seq.top.weak)
    · have e : Seq (RelSyntax.binary 1 56 54 55::Γ) (RelSyntax.indexed 100 1) :=
        Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top)
      exact (y.second.first.spec.spec.spec.weak.mp e).second.mp
        ((x.second.first.spec.spec.spec.weak.mp e).first.mp Seq.top.weak)
  exact (Seq.gen 47 r.intro.intro (clearSlots (by decide +kernel))).intro.intro.proof

private def negativeCase : Negation := by
  let p := conj (denial 101) (good 54)
  let Γ := [query 88 56 47,valid,p,input]
  have s : Seq Γ valid := Seq.top.weak
  have a : Seq Γ p := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have x := (h.second.first.second.spec.mp s).second.second.first.spec.spec.mp a.first
  have y := (h.second.second.first.second.spec.mp s).second.second.first.spec.spec.mp a.first
  have w := (h.second.second.second.spec.mp a.second).second.spec.mp s
  have r := y.second.mp (Seq.deny (w.weak.mp Seq.top) (x.first.weak.mp Seq.top.weak))
  exact (Seq.gen 47 r.intro.intro (clearSlots (by decide +kernel))).intro.intro.proof

private def arrowCase : Implication := by
  let p := conj (arrow 101) (conj (good 54) (good 55))
  let Γ := [query 88 56 47,valid,p,input]
  have s : Seq Γ valid := Seq.top.weak
  have a : Seq Γ p := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have x := (h.second.first.second.spec.mp s).second.second.second.first.spec.spec.spec.mp a.first
  have y := (h.second.second.first.second.spec.mp s).second.second.second.first.spec.spec.spec.mp a.first
  have l := (h.second.second.second.spec.mp a.second.first).second.spec.mp s
  have w := ((links h).mp a.second.second).first.spec.mp s
  have r := y.second.mp (Seq.intro (w.weak.mp ((x.first.mp Seq.top).weak.mp (l.weak.mp Seq.top))))
  exact (Seq.gen 47 r.intro.intro (clearSlots (by decide +kernel))).intro.intro.proof

private def allCase : Universal := by
  let p := conj (universal 100 101) (good 55)
  let Γ := [query 88 56 47,valid,p,input]
  have s : Seq Γ valid := Seq.top.weak
  have a : Seq Γ p := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have x := (h.second.first.second.spec.mp s).second.second.second.second.spec.spec.spec.mp a.first
  have y := (h.second.second.first.second.spec.mp s).second.second.second.second.spec.spec.spec.mp a.first
  have w : Seq Γ (imp (Tuple.maps 48 100 30) (imp (query 86 55 48) (query 89 55 48))) :=
    ((links h).mp a.second).first.inst 48 (by decide)
  have f := x.first.mp Seq.top
  have b := Seq.gen 48 (Seq.intro ((w.weak.mp Seq.top.first).mp (f.spec.weak.mp Seq.top)))
    (clearSlots (by decide +kernel))
  exact (Seq.gen 47 (y.second.mp b).intro.intro (clearSlots (by decide +kernel))).intro.intro.proof

def derive : Rule input result := inductionRule atomic negativeCase arrowCase allCase

end Compare
end Truth
end LTF.UG2.Arity
