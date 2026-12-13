/- Adapted for the G14 column construction from LTF/UG3/FixAll.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FixLevel

/-! The least counterexample is selected in the object theory. The
    index of the level at the top is handled separately, since it need
    not be an element of the set of smaller indices. -/
namespace LTF.UG2.Column.Fix
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (H sub)
open Height (D F)
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 4096

def input := conj (transitive 27) background
private def bad := neg (good 0)
private def failure := ex 0 (conj (mem 0 27) bad)
private def first := conj (conj (mem 1 27) (neg (good 1)))
  (all 2 (imp (mem 2 1) (neg (neg (good 2)))))

private def noFailure : Rule input (neg failure) := by
  have h : Seq [first,input] input := Seq.top.weak
  have m : Seq [first,input] first := Seq.top
  have d : Seq [first,input] (imp (mem 61 1) (neg (neg (good 61)))) :=
    m.second.inst 61 (by decide)
  have p : Seq [first,input] (below 1) :=
    Seq.gen 61 (Seq.intro (d.weak.mp Seq.top).dne) (fresh (by decide))
  have f : Seq [first,input] (sub 1 27) := Alpha.convert (h.first.spec.mp m.first.first) (by decide)
  have k := (((Seq.mp.liftTree step).mp h.second).mp f).mp p
  have n := Seq.gen 1 (Seq.deny k m.first.second) (fresh (by decide))
  let u := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have t := Tree.omitBind u u.bound (transitiveMinimumProof bad names)
  have a : Seq [input] (imp (transitive 27) (imp failure (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 27 (by decide)
  have g : Seq [input] input := Seq.top
  have b : Seq [input] (transitive 27) := g.first
  exact (Seq.deny n.weak ((a.mp b).weak.mp Seq.top)).intro.proof

def derive : Rule input (fixed D) := by
  have g : Seq [input] input := Seq.top
  have l : Seq [input] (below 27) := by
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.intro
    have w : Seq [neg (good 61),mem 61 27,input] failure := by
      apply Seq.deny (Seq.pair (Seq.top (p := mem 61 27)).weak (Seq.top (p := neg (good 61)))).weak
      exact (Seq.top (p := all 0 (neg (conj (mem 0 27) bad)))).inst 61 (by decide)
    exact Seq.raa w ((Seq.mp.liftTree noFailure).mp g.weak.weak)
  have s : Seq [input] (imp background (imp (sub 27 27) (imp (below 27) (good 27)))) :=
    (Seq.mp.liftTree (.generalize 1 step)).inst 27 (by decide)
  have r : Seq [input] (sub 27 27) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have q : Seq [input] (imp (query H 27 D) (fixed D)) :=
    (((s.mp g.second).mp r).mp l).inst D (by decide)
  exact (q.mp g.second.second.first).intro.proof

def fixesIndices := all 61 (imp (mem 61 27) (edge F 61 61))
def respects := all 61 (all 62 (imp (mem 61 27) (imp (query H 61 62)
  (imp (edge F 61 61) (localAt 62)))))

def stabilize : Rule respects (imp fixesIndices stable) := by
  let Γ := [query H 61 62,mem 61 27,fixesIndices,respects]
  have h : Seq Γ respects := Seq.top.weak.weak.weak
  have f : Seq Γ fixesIndices := Seq.top.weak.weak
  have d := ((h.spec.spec.mp Seq.top.weak).mp Seq.top).mp (f.spec.mp Seq.top.weak)
  have u := Seq.gen 62 d.intro.intro (fresh (by decide))
  exact (Seq.gen 61 u (fresh (by decide))).intro.intro.proof

end LTF.UG2.Column.Fix
