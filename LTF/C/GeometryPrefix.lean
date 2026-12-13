import LTF.C.GeometryOrbit
import LTF.C.CopySeed

/-! Apply the original critical sequence order and predecessor calculation
to the exact prefix represented in the right power construction. Keep
the full embedding until the input point is proved to lie in D. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (edge)
open EntryCanon (query)
open CopySeed (oldSeed oldNames qSeed)
set_option maxRecDepth 8192

private theorem clearPoints {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def pointInput : Rule oldSeed PointCut.input := by
  have h : Seq [oldSeed] oldSeed := Seq.top
  have m := h.first.second.second.second
  have r := h.second.first
  have c := h.second.second.second.first
  have l := h.second.second.second.second
  have t : Seq [oldSeed] (wrap OpenB.context PointCut.order) :=
    Seq.mp.liftTree PointSequence.collect.first.proof
  have x := (((t.mp m.second).mp r.first).mp r.second.first).mp r.second.second.first
  have y := (((x.mp r.second.second.second.first).mp r.second.second.second.second.first).mp
    r.second.second.second.second.second).mp h.second.second.first
  have z := (((y.mp m.first).mp c.first).mp c.second.second.second.second).mp c.second.first
  have o : Seq [oldSeed] PointCut.order := (z.mp c.second.second.first).mp c.second.second.second.first
  have f : Seq [oldSeed] ChainTail.ranged := Alpha.convert c.first.second (by decide +kernel)
  have i : Seq [oldSeed] (ChainTail.value 30 33) := Seq.pair l.first (f.spec.spec.mp l.first)
  have j : Seq [oldSeed] (ChainTail.value 31 34) := Seq.pair l.second.first
    (((f.inst 31 (by decide)).inst 34 (by decide)).mp l.second.first)
  have k : Seq [oldSeed] (ChainTail.value 0 36) := Seq.pair l.second.second.first
    (((f.inst 0 (by decide)).inst 36 (by decide)).mp l.second.second.first)
  have a := l.second.second.second
  have b : Seq [oldSeed] ChainTail.both := Seq.pair (Seq.pair i (Seq.pair j a.second.second.first))
    (Seq.pair j (Seq.pair k a.second.second.second))
  have d : Seq [oldSeed] StrictTail.chain := Seq.pair b (Seq.pair a.first a.second.first)
  have g : Seq [oldSeed] PointCut.guards := Seq.pair h.first.first
    (Seq.pair h.first.second.first h.first.second.second.first)
  exact (Seq.pair o (Seq.pair m.first (Seq.pair g d))).intro.proof

private def oldLink := all 53 (all 27 (imp PointCut.names (conj Right.below Right.points)))
private def rawLink : Rule PointCut.input (imp IndexCut.agrees oldLink) := by
  let Γ := [IndexCut.agrees,PointCut.input]
  have x : Seq (PointCut.names::Γ) PointCut.input := Seq.top.weak.weak
  have i := (Seq.mp.liftTree PointCut.indices).mp x
  have t : Seq (PointCut.names::Γ) PointCut.fields :=
    (Seq.mp.liftTree PointCut.read).mp (Seq.pair x (Seq.pair i (Seq.pair Seq.top Seq.top.weak)))
  have a := Seq.gen 27 t.first.intro (clearPoints (by decide +kernel))
  exact (Seq.gen 53 a (clearPoints (by decide +kernel))).intro.intro.proof

private def qPrefix := all 24 (all 26 (iff (query 51 24 26)
  (conj (mem 24 80) (query 87 24 26))))
private def newLink := all 53 (all 55 (imp (conj (eq 86 53) (eq 27 55))
  (conj (Right.below.change 27 55) Right.points)))
private def oldRule := imp oldSeed (imp IndexCut.agrees oldLink)
private def newRule := imp qSeed (imp qPrefix newLink)
private def oldAll := DirectRules.quantify (30 :: oldNames) oldRule
private def newAll := DirectRules.quantify (0 :: CopySeed.names) newRule

private def generalizePoints {p : Formula} (d : Tree p) :
    (vs : List Nat) → Tree (DirectRules.quantify vs p)
  | [] => d
  | i :: vs => Tree.generalize i (generalizePoints d vs)

private def openPoints {p : Formula} :
    (vs : List Nat) → Tree (DirectRules.quantify vs p) → Tree p
  | [], d => d
  | i :: vs, d => openPoints vs (Tree.specSelf (x:=i) (p:=DirectRules.quantify vs p) d)

private theorem pointNames : Alpha.check 220 oldAll newAll = true := by decide +kernel

private def renamedPoints : Tree newRule := by
  have q : Seq [oldSeed] PointCut.input := ⟨pointInput⟩
  have d : Tree oldRule := ((Seq.mp.liftTree rawLink).mp q).intro.proof
  have x : Tree oldAll := generalizePoints d (30 :: oldNames)
  have y : Tree newAll := Tree.mp (Alpha.sound 220 oldAll newAll pointNames) x
  exact openPoints (p:=newRule) (0 :: CopySeed.names) y

private def queryPrefix : Rule prefixU qPrefix := by
  have h : Seq [prefixU] prefixU := Seq.top
  have p : Seq [prefixU] (iff (edge 51 24 26) (conj (mem 24 80) (edge 87 24 26))) :=
    (h.inst 24 (by decide)).inst 26 (by decide)
  have e : Seq [prefixU] (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))
  have u : Seq [prefixU] (iff (query 51 24 26) (edge 51 24 26)) :=
    ((e.inst 51 (by decide)).inst 24 (by decide)).inst 26 (by decide)
  have v : Seq [prefixU] (iff (query 87 24 26) (edge 87 24 26)) :=
    ((e.inst 87 (by decide)).inst 24 (by decide)).inst 26 (by decide)
  let a := conj (mem 24 80) (query 87 24 26)
  have f : Seq [query 51 24 26,prefixU] a := by
    have d := p.first.weak.mp (u.first.weak.mp Seq.top)
    exact Seq.pair d.first (v.second.weak.mp d.second)
  have b : Seq [a,prefixU] (query 51 24 26) := by
    have k : Seq [a,prefixU] a := Seq.top
    exact u.second.weak.mp (p.second.weak.mp (Seq.pair k.first (v.first.weak.mp k.second)))
  have d := Seq.gen 26 (Seq.pair f.intro b.intro) (clearPoints (by decide))
  exact (Seq.gen 24 d (clearPoints (by decide))).intro.proof

def prefixPoints : Rule seed (imp prefixU (conj Right.below RestrictedPoints.fullPoints)) := by
  let Γ := [prefixU,seed]
  have s : Seq Γ seed := Seq.top.weak
  have d : Seq Γ newLink := ((Seq.mp.liftTree renamedPoints).mp
    ((Seq.mp.liftTree CopySeed.reverse).mp s)).mp ((Seq.mp.liftTree queryPrefix).mp Seq.top)
  have f : Seq Γ (imp (conj (eq 86 86) (eq 27 27))
      (conj Right.below RestrictedPoints.fullPoints)) :=
    (d.inst 86 (by decide)).inst 27 (by decide)
  exact (f.mp (Seq.pair (Seq.ax (.refl 86)) (Seq.ax (.refl 27)))).intro.intro.proof

def pointsOnPowers : Rule powers (conj Right.below RestrictedPoints.fullPoints) := by
  have h : Seq [powers] powers := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first
  have s : Seq [powers] seed := c.first.first.first.first.first
  exact (((Seq.mp.liftTree prefixPoints).mp s).mp h.second.first).intro.proof

def below : Rule powers Right.below := by
  have h : Seq [powers] (conj Right.below RestrictedPoints.fullPoints) := ⟨pointsOnPowers⟩
  exact h.first.intro.proof

def points : Rule powers Right.points := by
  have h : Seq [powers] powers := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first
  have r := (Seq.mp.liftTree rank).mp c
  have m : Seq [powers] RestrictedPoints.mapAt := c.first.first.first.second.second.second
  have d : Seq [powers] (conj Right.below RestrictedPoints.fullPoints) := ⟨pointsOnPowers⟩
  exact (((((Seq.mp.liftTree RestrictedPoints.derive).mp r).mp m).mp d.first).mp d.second).intro.proof

#check prefixPoints
#print axioms prefixPoints
#print axioms below
#print axioms points
end LTF.C.Hilbert.C2.Geometry
