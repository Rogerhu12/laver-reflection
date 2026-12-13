import LTF.UG2.Canonical
import LTF.UG2.Arity.RelAgreement

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/Relativization.lean. -/
/-! The local and ambient truth tables use arities n and n+1. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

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

abbrev Satisfaction := Rule (conj natural language) (ex 102 (ex 103 (conj left right)))
abbrev Relativization := Rule comparisonData relative

def raw := read (B.EmbeddingFormula.agreement (53 : Fin 104) 100 30 91 101 102 103)
def result := conj language (conj left (conj right raw))
def answer := ex 101 (ex 102 (ex 103 result))
def ambient := conj bigLanguage (conj bigLeft (conj bigRight ambientAgreement))

private def canonical {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (hp : p.bound ≤ 512) (hq : q.bound ≤ 512)
    (e : Canonical.check 512 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Canonical.verified p q hp hq e)).mp d

def supply : Rule original (imp natural (imp (succAt 100 70)
    (Height.block [71,72,73] ambient))) := by
  let Γ := [succAt 100 70,natural,original]
  have h : Seq Γ original := Seq.top.weak.weak
  let next := read (B.ArithGraph.natural (70 : Fin 101))
  have s : Seq Γ (all 100 (imp natural (all 70 (imp (succAt 100 70) next)))) :=
    convert (Seq.mp.liftTree Induction.natStep) (by decide +kernel)
  have k := (s.spec.mp Seq.top.weak).spec.mp Seq.top
  -- Normalize the implication as a whole, before applying its
  -- antecedent. The instantiated conclusion contains both tables.
  have f : Seq Γ (imp next (Height.block [71,72,73] ambient)) :=
    canonical (h.second.inst 70 (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact (f.mp k).intro.intro.intro.proof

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

end LTF.UG2.Arity
