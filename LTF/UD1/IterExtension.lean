import LTF.UD1.IterPair
import LTF.U1.Adjunction

/-! Adjoin one graph entry. The reverse implication distinguishes an
old cell from the entire ordered pair just added. No functionality
hypothesis is needed for this construction. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

def oldCells := all 161 (all 162 (imp (cell 130 161 162) (cell 160 161 162)))
def newCells (i : Nat) := all 161 (all 162 (imp (cell 160 161 162)
  (either (cell 130 161 162) (conj (eq 161 i) (eq 162 142)))))
def newMembers (i : Nat) := all 161 (imp (mem 161 160)
  (either (mem 161 130) (K 161 i 142)))
def extension (i : Nat) := conj (cell 160 i 142)
  (conj oldCells (conj (newCells i) (newMembers i)))

private def raw := Junk.add 130 22 160
private def pair := K 22 137 142
private def ctx := [raw,pair]

private def members : Seq ctx (newMembers 137) := by
  have d : Seq ctx raw := Seq.top
  have a : Seq ctx (conj (imp (mem 161 130) (mem 161 160))
      (imp (mem 161 160) (either (mem 161 130) (eq 161 22)))) :=
    d.second.inst 161 (by decide)
  have s : Seq ctx (imp (eq 161 22) (eq 22 161)) :=
    ((Seq.mp.liftTree reverseEq).inst 161 (by decide)).inst 22 (by decide)
  apply Seq.gen 161 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Δ := neg (mem 161 130)::mem 161 160::ctx
  have e : Seq Δ (eq 161 22) := (a.second.weak.weak.mp Seq.top.weak).mp Seq.top
  have p : Seq Δ pair := Seq.top.weak.weak.weak
  exact eqMove (s.weak.weak.mp e) p (by decide)

private def preserved : Seq ctx oldCells := by
  have d : Seq ctx raw := Seq.top
  have a : Seq ctx (conj (imp (mem 163 130) (mem 163 160))
      (imp (mem 163 160) (either (mem 163 130) (eq 163 22)))) :=
    d.second.inst 163 (by decide)
  apply Seq.gen 161 _ (fresh (by decide))
  apply Seq.gen 162 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact Seq.witness 163 (Seq.pair (a.first.weak.weak.mp Seq.top.first) Seq.top.second)

private def reverse : Seq ctx (newCells 137) := by
  have d : Seq ctx (imp (mem 163 160) (either (mem 163 130) (K 163 137 142))) :=
    members.inst 163 (by decide)
  have z : Seq ctx (imp (K 163 161 162) (imp (K 163 137 142)
      (conj (eq 161 137) (eq 162 142)))) :=
    (((((Seq.mp.liftTree coordinates).inst 163 (by decide)).inst 161
      (by decide)).inst 162 (by decide)).inst 137 (by decide)).inst 142 (by decide)
  apply Seq.gen 161 _ (fresh (by decide))
  apply Seq.gen 162 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  have t : Seq (neg (cell 130 161 162)::cell 160 161 162::ctx) (cell 160 161 162) :=
    Seq.top.weak
  apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
  let Δ := conj (mem 163 160) (K 163 161 162)::neg (cell 130 161 162)::cell 160 161 162::ctx
  have a : Seq Δ (conj (mem 163 160) (K 163 161 162)) := Seq.top
  have n : Seq Δ (neg (mem 163 130)) :=
    Seq.deny (Seq.witness 163 (Seq.pair Seq.top a.second.weak)) Seq.top.weak.weak
  exact (z.weak.weak.weak.mp a.second).mp ((d.weak.weak.weak.mp a.first).mp n)

def appendOne : Tree (all 137 (ex 160 (extension 137))) := by
  have p : Seq [] (ex 22 pair) :=
    ((Seq.mp.liftTree makePair).inst 137 (by decide)).inst 142 (by decide)
  have a : Seq [] (ex 160 raw) :=
    Alpha.convert (((Seq.mp.liftTree Junk.adjoin).inst 130 (by decide)).inst 22
      (by decide)) (by decide)
  have x : Seq ctx raw := Seq.top
  have y : Seq ctx pair := Seq.top.weak
  have c : Seq ctx (cell 160 137 142) := give 22 (Seq.pair x.first y) (by decide) rfl
  have e : Seq ctx (extension 137) :=
    Seq.pair c (Seq.pair preserved (Seq.pair reverse members))
  have r : Seq [] (ex 160 (extension 137)) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx a.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 160 e
  exact Tree.generalize 137 r.proof

#print axioms appendOne
end LTF.UD1.Iteration
