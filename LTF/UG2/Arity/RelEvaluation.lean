import LTF.UG2.Arity.RelConstructor

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelEvaluation.lean. -/
/-! A single evaluation predicate, parameterized by the two input
relations. Its alternatives may be simplified under any known tag. -/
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

def token (k : Kind) (p s : Nat) := ex 57 (ex 58
  (conj (shape k p 57 58) (literal k s 57 58)))
private def either (p q : Formula) := imp (neg p) q
def value (p s : Nat) := either (token .equal p s) (either (token .member p s)
  (either (token .negative p s) (either (token .arrow p s) (token .binder p s))))

private def leftIn {Γ : List Formula} {p q : Formula} (h : Seq Γ p) : Seq Γ (either p q) :=
  Seq.intro (Seq.boom h.weak Seq.top)
private def rightIn {Γ : List Formula} {p q : Formula} (h : Seq Γ q) : Seq Γ (either p q) :=
  Seq.intro h.weak
private def combine {Γ : List Formula} {p q r : Formula} (a : Seq Γ (imp p r))
    (b : Seq Γ (imp q r)) : Seq Γ (imp (either p q) r) :=
  Seq.intro (splitCase Seq.top (a.weak.weak.mp Seq.top) (b.weak.weak.mp Seq.top))

private def fromToken (k l : Kind) : Rule (shape k 56 54 55)
    (imp (token l 56 47) (literal k 47 54 55)) := by
  let Γ := [token l 56 47,shape k 56 54 55]
  have h : Seq Γ (shape k 56 54 55) := Seq.top.weak
  have t : Seq Γ (token l 56 47) := Seq.top
  have u := (Seq.mp.liftTree (respect k l)).mp h
  let p := conj (shape l 56 57 58) (literal l 47 57 58)
  have z : Seq Γ (literal k 47 54 55) := by
    apply Seq.obtainEx t _ (clearSlots (by cases k <;> cases l <;> decide)) (by cases k <;> decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by cases k <;> cases l <;> decide)) (by cases k <;> decide)
    have a : Seq (p::ex 58 p::Γ) p := Seq.top
    exact (u.weak.weak.mp a.first).mp a.second
  exact z.intro.intro.proof

private def introduce (k : Kind) : Rule (shape k 56 54 55)
    (imp (literal k 47 54 55) (value 56 47)) := by
  let Γ := [literal k 47 54 55,shape k 56 54 55]
  have a : Seq Γ (shape k 56 54 55) := Seq.top.weak
  have b : Seq Γ (literal k 47 54 55) := Seq.top
  have e : Seq Γ (ex 58 (conj (shape k 56 54 58) (literal k 47 54 58))) := by
    cases k <;> exact existsAt 55 (Seq.pair a b) (by decide)
  have t : Seq Γ (token k 56 47) := by
    cases k <;> exact existsAt 54 e (by decide)
  have z : Seq Γ (value 56 47) := by
    cases k
    · exact leftIn t
    · exact rightIn (leftIn t)
    · exact rightIn (rightIn (leftIn t))
    · exact rightIn (rightIn (rightIn (leftIn t)))
    · exact rightIn (rightIn (rightIn (rightIn t)))
  exact z.intro.intro.proof

def interpret (k : Kind) : Rule (shape k 56 54 55)
    (iff (value 56 47) (literal k 47 54 55)) := by
  have h : Seq [shape k 56 54 55] (shape k 56 54 55) := Seq.top
  have f (l : Kind) := (Seq.mp.liftTree (fromToken k l)).mp h
  have r := combine (f .equal) (combine (f .member)
    (combine (f .negative) (combine (f .arrow) (f .binder))))
  exact (Seq.pair r ((Seq.mp.liftTree (introduce k)).mp h)).intro.proof

end Truth
end LTF.UG2.Arity
