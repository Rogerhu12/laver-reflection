import LTF.UG1.RelBoolean

/-! A padded tuple keeps all old coordinates, so equality and membership
use the identical code in the language with one extra slot. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace RelSyntax

private def indices (n : Nat) := conj (mem 54 n) (mem 55 n)
private def points (s t : Nat) := conj (indices 100) (agreesOn s t 100)
private def pairAt (s : Nat) (p : Formula) := conj (query s 54 45) (conj (query s 55 46) p)
private def forward (p : Formula) : Rule (points 47 48)
    (imp (lookup 47 p) (lookup 48 p)) := by
  have h : Seq [points 47 48] (points 47 48) := Seq.top
  have a : Seq [points 47 48] (imp (mem 54 100)
      (all 38 (iff (query 47 54 38) (query 48 54 38)))) := h.second.inst 54 (by decide +kernel)
  have b : Seq [points 47 48] (imp (mem 55 100)
      (all 38 (iff (query 47 55 38) (query 48 55 38)))) := h.second.inst 55 (by decide +kernel)
  have x : Seq [points 47 48] (iff (query 47 54 45) (query 48 54 45)) :=
    (a.mp h.first.first).inst 45 (by decide +kernel)
  have y : Seq [points 47 48] (iff (query 47 55 46) (query 48 55 46)) :=
    (b.mp h.first.second).inst 46 (by decide +kernel)
  let Γ := [lookup 47 p,points 47 48]
  have d : Seq Γ (lookup 48 p) := by
    apply Seq.obtainEx Seq.top _ _ (by simp [lookup,ex,occurs])
    · apply Seq.obtainEx Seq.top _ _ (by simp [lookup,ex,occurs])
      · have m : Seq (pairAt 47 p::ex 46 (pairAt 47 p)::Γ) (pairAt 47 p) := Seq.top
        exact Seq.witness 45 (Seq.witness 46 (Seq.pair (x.first.weak.weak.weak.mp m.first)
          (Seq.pair (y.first.weak.weak.weak.mp m.second.first) m.second.second)))
      · have clear : Fresh 46 [points 47 48] := clearSlots (by decide +kernel)
        exact (clear.cons (by simp [lookup,ex,occurs])).cons (by simp [ex,occurs])
    · have clear : Fresh 45 [points 47 48] := clearSlots (by decide +kernel)
      exact clear.cons (by simp [lookup,ex,occurs])
  exact d.intro.intro.proof

private def bothTests (s t : Nat) :=
  conj (iff (lookup s (eq 45 46)) (lookup t (eq 45 46)))
    (iff (lookup s (mem 45 46)) (lookup t (mem 45 46)))

private def transfer : Tree (all 47 (all 48 (imp (points 47 48) (bothTests 47 48)))) := by
  have h : Seq [points 47 48] (points 47 48) := Seq.top
  have y : Seq [points 47 48] (points 48 47) := by
    have a := h.second.spec.weak.mp Seq.top
    have b := Seq.gen 38 (flipRead a.spec) (clearSlots (by decide +kernel))
    exact Seq.pair h.first (Seq.gen 37 b.intro (clearSlots (by decide +kernel)))
  let swapped := fun p => Tree.generalize 47 (Tree.generalize 48 (forward p))
  have e : Seq [points 47 48] (imp (points 48 47)
      (imp (lookup 48 (eq 45 46)) (lookup 47 (eq 45 46)))) := by
    have v : Seq [points 47 48] (all 47 (all 49 (imp (points 47 49)
        (imp (lookup 47 (eq 45 46)) (lookup 49 (eq 45 46)))))) :=
      fastConvert (Seq.mp.liftTree (swapped (eq 45 46))) (by decide +kernel)
    exact (v.inst 48 (by decide +kernel)).inst 47 (by decide +kernel)
  have m : Seq [points 47 48] (imp (points 48 47)
      (imp (lookup 48 (mem 45 46)) (lookup 47 (mem 45 46)))) := by
    have v : Seq [points 47 48] (all 47 (all 49 (imp (points 47 49)
        (imp (lookup 47 (mem 45 46)) (lookup 49 (mem 45 46)))))) :=
      fastConvert (Seq.mp.liftTree (swapped (mem 45 46))) (by decide +kernel)
    exact (v.inst 48 (by decide +kernel)).inst 47 (by decide +kernel)
  have a := Seq.pair ((Seq.mp.liftTree (forward (eq 45 46))).mp h) (e.mp y)
  have b := Seq.pair ((Seq.mp.liftTree (forward (mem 45 46))).mp h) (m.mp y)
  exact Tree.generalize 47 (Tree.generalize 48 (Seq.pair a b).intro.proof)

def inclusion (i : Nat) := imp (mem i 100) (mem i 70)
private def more : Rule (succAt 100 70) (conj (inclusion 54) (inclusion 55)) := by
  have h : Seq [succAt 100 70] (succAt 100 70) := Seq.top
  have a : Seq [succAt 100 70] (succMember 54) := h.inst 54 (by decide +kernel)
  have b : Seq [succAt 100 70] (succMember 55) := h.inst 55 (by decide +kernel)
  have l : Seq [succAt 100 70] (inclusion 54) :=
    Seq.intro (a.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top)))
  have r : Seq [succAt 100 70] (inclusion 55) :=
    Seq.intro (b.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top)))
  exact (Seq.pair l r).intro.proof

private def ctx := [atom 100,comparisonData]
private def extended : Seq ctx (atom 70) := by
  have a : Seq ctx (atom 100) := Seq.top
  have d : Seq ctx comparisonData := Seq.top.weak
  have i := (Seq.mp.liftTree more).mp d.second.second.first
  exact Seq.pair (i.first.mp a.first) (Seq.pair (i.second.mp a.second.first) a.second.second)

private def atomLeft : Seq ctx (leftAt 56 56) := by
  let Γ := validPair 104 74 30 84::ctx
  have p : Seq Γ (validPair 104 74 30 84) := Seq.top
  have a : Seq Γ (atom 100) := Seq.top.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak
  have b : Seq Γ (atom 70) := extended.weak
  have l := ((Seq.mp.liftTree leftLaws).mp h.second.second.second.first.second.first).mp p.first
  have w := ((Seq.mp.liftTree bigLeftLaws).mp h.second.second.second.second.second.first).mp
    p.second.first
  have k : Seq Γ (imp (points 104 74) (bothTests 104 74)) :=
    ((Seq.mp.liftTree transfer).inst 104 (by decide +kernel)).inst 74 (by decide +kernel)
  have e := k.mp (Seq.pair (Seq.pair a.first a.second.first) p.second.second.second)
  have z : Seq Γ (iff (query 102 56 104) (query 72 56 74)) := by
    apply splitCase a.second.second
    · have i := l.first.spec.spec.spec.weak.mp
        (Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top))
      have j := w.first.spec.spec.spec.weak.mp
        (Seq.pair b.first.weak (Seq.pair b.second.first.weak Seq.top))
      exact chainRead i (chainRead e.first.weak (flipRead j))
    · have i := l.second.first.spec.spec.spec.weak.mp
        (Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top))
      have j := w.second.first.spec.spec.spec.weak.mp
        (Seq.pair b.first.weak (Seq.pair b.second.first.weak Seq.top))
      exact chainRead i (chainRead e.second.weak (flipRead j))
  exact Seq.gen 104 (Seq.gen 74 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def atomRight : Seq ctx (rightAt 56 56) := by
  let Γ := validPair 105 75 91 85::ctx
  have p : Seq Γ (validPair 105 75 91 85) := Seq.top
  have a : Seq Γ (atom 100) := Seq.top.weak
  have h : Seq Γ comparisonData := Seq.top.weak.weak
  have b : Seq Γ (atom 70) := extended.weak
  have l := ((Seq.mp.liftTree rightLaws).mp h.second.second.second.first.second.second).mp p.first
  have w := ((Seq.mp.liftTree bigRightLaws).mp h.second.second.second.second.second.second).mp
    p.second.first
  have k : Seq Γ (imp (points 105 75) (bothTests 105 75)) :=
    ((Seq.mp.liftTree transfer).inst 105 (by decide +kernel)).inst 75 (by decide +kernel)
  have e := k.mp (Seq.pair (Seq.pair a.first a.second.first) p.second.second.second)
  have z : Seq Γ (iff (query 103 56 105) (query 73 56 75)) := by
    apply splitCase a.second.second
    · have i := l.first.spec.spec.spec.weak.mp
        (Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top))
      have j := w.first.spec.spec.spec.weak.mp
        (Seq.pair b.first.weak (Seq.pair b.second.first.weak Seq.top))
      exact chainRead i (chainRead e.first.weak (flipRead j))
    · have i := l.second.first.spec.spec.spec.weak.mp
        (Seq.pair a.first.weak (Seq.pair a.second.first.weak Seq.top))
      have j := w.second.first.spec.spec.spec.weak.mp
        (Seq.pair b.first.weak (Seq.pair b.second.first.weak Seq.top))
      exact chainRead i (chainRead e.second.weak (flipRead j))
  exact Seq.gen 105 (Seq.gen 75 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def atoms : Atom := by
  have h : Seq ctx comparisonData := Seq.top.weak
  have m := (grammarHere h).first.spec.spec.spec.mp extended
  have r : Seq ctx (represents 56 56) := Seq.pair m (Seq.pair atomLeft atomRight)
  have z : Seq ctx (good 56) := existsAt 56 r (by decide +kernel)
  exact z.intro.intro.proof

def fromQuantifier (q : Universal) : Relativization :=
  inductionRule atoms negation implication q

end RelSyntax
end LTF.UG1.Rel
