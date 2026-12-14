import LTF.UG1.RelClauses

/-! Closure of simultaneous representation under the Boolean constructors.
The witnesses are tags on the previously selected larger formulas. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace RelSyntax

private def notIff {Γ : List Formula} {p q : Formula} (a : Seq Γ (iff p q)) :
    Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (a.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (a.first.weak.weak.mp Seq.top) Seq.top.weak))

private def impIff {Γ : List Formula} {p q r s : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff r s)) : Seq Γ (iff (imp p r) (imp q s)) := by
  have f : Seq (q::imp p r::Γ) (imp p r) := Seq.top.weak
  have g : Seq (p::imp q s::Γ) (imp q s) := Seq.top.weak
  exact Seq.pair (Seq.intro (Seq.intro (b.first.weak.weak.mp
    (f.mp (a.second.weak.weak.mp Seq.top)))))
    (Seq.intro (Seq.intro (b.second.weak.weak.mp (g.mp (a.first.weak.weak.mp Seq.top)))))

private def negArgs := conj (denial 101) (good 54)
private def negTag := tag 2 57 107
private def negCtx := [negTag,represents 54 107,negArgs,comparisonData]

private def negLeft : Seq negCtx (leftAt 56 57) := by
  let Γ := validPair 104 74 30 84::negCtx
  have p : Seq Γ (validPair 104 74 30 84) := Seq.top
  have g : Seq Γ (represents 54 107) := Seq.top.weak.weak
  have n : Seq Γ negArgs := Seq.top.weak.weak.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak.weak.weak
  have l := ((Seq.mp.liftTree leftLaws).mp h.second.second.second.first.second.first).mp p.first
  have b := ((Seq.mp.liftTree bigLeftLaws).mp h.second.second.second.second.second.first).mp
    p.second.first
  have k : Seq Γ (imp (conj (mem 107 71) negTag)
      (iff (query 72 57 74) (neg (query 72 107 74)))) :=
    (b.second.second.first.inst 107 (by decide +kernel)).inst 57 (by decide +kernel)
  have e := g.second.first.spec.spec.mp p
  have a := l.second.second.first.spec.spec.mp n.first
  have w := k.mp (Seq.pair g.first Seq.top.weak)
  have z := chainRead a (chainRead (notIff e) (flipRead w))
  exact Seq.gen 104 (Seq.gen 74 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def negRight : Seq negCtx (rightAt 56 57) := by
  let Γ := validPair 105 75 91 85::negCtx
  have p : Seq Γ (validPair 105 75 91 85) := Seq.top
  have g : Seq Γ (represents 54 107) := Seq.top.weak.weak
  have n : Seq Γ negArgs := Seq.top.weak.weak.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak.weak.weak
  have l := ((Seq.mp.liftTree rightLaws).mp h.second.second.second.first.second.second).mp p.first
  have b := ((Seq.mp.liftTree bigRightLaws).mp h.second.second.second.second.second.second).mp
    p.second.first
  have k : Seq Γ (imp (conj (mem 107 71) negTag)
      (iff (query 73 57 75) (neg (query 73 107 75)))) :=
    (b.second.second.first.inst 107 (by decide +kernel)).inst 57 (by decide +kernel)
  have e := g.second.second.spec.spec.mp p
  have a := l.second.second.first.spec.spec.mp n.first
  have w := k.mp (Seq.pair g.first Seq.top.weak)
  have z := chainRead a (chainRead (notIff e) (flipRead w))
  exact Seq.gen 105 (Seq.gen 75 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def negation : Negation := by
  let Γ := [negArgs,comparisonData]
  have n : Seq Γ negArgs := Seq.top
  have a : Seq Γ (ex 57 negTag) :=
    fastConvert ((Seq.mp.liftTree (Tree.generalize 31 SyntaxTags.negExists)).inst 107
      (by decide +kernel)) (by decide +kernel)
  have h : Seq negCtx comparisonData := Seq.top.weak.weak.weak
  have g : Seq negCtx (represents 54 107) := Seq.top.weak
  have t : Seq negCtx (imp (conj (mem 107 71) negTag) (mem 57 71)) :=
    ((grammarHere h).second.first.inst 107 (by decide +kernel)).inst 57 (by decide +kernel)
  have v : Seq negCtx (represents 56 57) := Seq.pair (t.mp (Seq.pair g.first Seq.top))
    (Seq.pair negLeft negRight)
  have z : Seq Γ (good 56) := by
    apply Seq.obtainEx n.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact existsAt 57 v (by decide +kernel)
  exact z.intro.intro.proof

private def impArgs := conj (arrow 101) (conj (good 54) (good 55))
private def impTag := binary 3 57 58 59
private def impCtx := [impTag,represents 55 59,represents 54 58,impArgs,comparisonData]
private def guard := conj (mem 58 71) (conj (mem 59 71) impTag)

private def formed : Seq impCtx guard := by
  have a : Seq impCtx (represents 54 58) := Seq.top.weak.weak
  have b : Seq impCtx (represents 55 59) := Seq.top.weak
  exact Seq.pair a.first (Seq.pair b.first Seq.top)

private def impLeft : Seq impCtx (leftAt 56 57) := by
  let Γ := validPair 104 74 30 84::impCtx
  have p : Seq Γ (validPair 104 74 30 84) := Seq.top
  have f : Seq Γ (represents 54 58) := Seq.top.weak.weak.weak
  have g : Seq Γ (represents 55 59) := Seq.top.weak.weak
  have n : Seq Γ impArgs := Seq.top.weak.weak.weak.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak.weak.weak.weak
  have l := ((Seq.mp.liftTree leftLaws).mp h.second.second.second.first.second.first).mp p.first
  have b := ((Seq.mp.liftTree bigLeftLaws).mp h.second.second.second.second.second.first).mp
    p.second.first
  have k : Seq Γ (imp guard
      (iff (query 72 57 74) (imp (query 72 58 74) (query 72 59 74)))) :=
    ((b.second.second.second.first.inst 58 (by decide +kernel)).inst 59 (by decide +kernel)).inst 57 (by decide +kernel)
  have e := impIff (f.second.first.spec.spec.mp p) (g.second.first.spec.spec.mp p)
  have a := l.second.second.second.first.spec.spec.spec.mp n.first
  have z := chainRead a (chainRead e (flipRead (k.mp formed.weak)))
  exact Seq.gen 104 (Seq.gen 74 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def impRight : Seq impCtx (rightAt 56 57) := by
  let Γ := validPair 105 75 91 85::impCtx
  have p : Seq Γ (validPair 105 75 91 85) := Seq.top
  have f : Seq Γ (represents 54 58) := Seq.top.weak.weak.weak
  have g : Seq Γ (represents 55 59) := Seq.top.weak.weak
  have n : Seq Γ impArgs := Seq.top.weak.weak.weak.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak.weak.weak.weak
  have l := ((Seq.mp.liftTree rightLaws).mp h.second.second.second.first.second.second).mp p.first
  have b := ((Seq.mp.liftTree bigRightLaws).mp h.second.second.second.second.second.second).mp
    p.second.first
  have k : Seq Γ (imp guard
      (iff (query 73 57 75) (imp (query 73 58 75) (query 73 59 75)))) :=
    ((b.second.second.second.first.inst 58 (by decide +kernel)).inst 59 (by decide +kernel)).inst 57 (by decide +kernel)
  have e := impIff (f.second.second.spec.spec.mp p) (g.second.second.spec.spec.mp p)
  have a := l.second.second.second.first.spec.spec.spec.mp n.first
  have z := chainRead a (chainRead e (flipRead (k.mp formed.weak)))
  exact Seq.gen 105 (Seq.gen 75 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def implication : Implication := by
  let Γ := [impArgs,comparisonData]
  have n : Seq Γ impArgs := Seq.top
  have a : Seq Γ (ex 58 (represents 54 58)) := fastConvert n.second.first (by decide +kernel)
  have b : Seq Γ (ex 59 (represents 55 59)) := fastConvert n.second.second (by decide +kernel)
  have e : Seq Γ (ex 57 impTag) :=
    fastConvert (((Seq.mp.liftTree (binaryExists 3)).inst 58 (by decide +kernel)).inst 59
      (by decide +kernel)) (by decide +kernel)
  have h : Seq impCtx comparisonData := Seq.top.weak.weak.weak.weak
  have t : Seq impCtx (imp guard (mem 57 71)) :=
    (((grammarHere h).second.second.first.inst 58 (by decide +kernel)).inst 59 (by decide +kernel)).inst 57 (by decide +kernel)
  have v : Seq impCtx (represents 56 57) := Seq.pair (t.mp formed) (Seq.pair impLeft impRight)
  have z : Seq Γ (good 56) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx e.weak.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact existsAt 57 v (by decide +kernel)
  exact z.intro.intro.proof

end RelSyntax
end LTF.UG1.Rel
