import LTF.C.GeometryPrefix
import LTF.C.MemberTest

/-! Extract strict motion from the actual successor edge of the initial
entry of the prefix. Smaller ordinals are fixed by the very same map. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (edge)
open EntryCanon (query)
open CopySeed (oldSeed oldNames qSeed)
set_option maxRecDepth 8192

private theorem motionFresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def firstData := conj (succAt 31 0) (conj (succAt 0 6)
  (conj InitialIndex.initial (conj (Coordinate.single 7 6) (conj ChainTail.ranged
    (conj ChainTail.iteration (conj CriticalMove.result CriticalMove.fixes))))))

private def firstSource : Rule oldSeed firstData := by
  have h : Seq [oldSeed] oldSeed := Seq.top
  have c := h.second.second.second.first
  have k := c.second.second.second.first
  have o : Seq [oldSeed] CriticalMove.linear :=
    Alpha.convert h.second.first.first.first.second.second (by decide +kernel)
  have f : Seq [oldSeed] CriticalMove.fixes := Alpha.convert k.second.second.second (by decide)
  have n : Seq [oldSeed] (neg (query 5 9 9)) := Alpha.convert k.second.second.first (by decide)
  have v : Seq [oldSeed] CriticalMove.given := Seq.pair k.first (Seq.pair n (Seq.pair f o))
  have m := (Seq.mp.liftTree MemberTest.members).mp h.second.second.first
  have u := ((Seq.mp.liftTree CriticalMove.up).mp v).mp m
  have s : Seq [oldSeed] InitialIndex.initial := Seq.pair c.second.first
    (Alpha.convert c.second.second.first (by decide))
  have t : Seq [oldSeed] (Coordinate.total 7 6) := Alpha.convert c.first.first.second (by decide +kernel)
  have z : Seq [oldSeed] (imp (Coordinate.total 7 6) (Coordinate.single 7 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 7 (by decide)).inst 6 (by decide)
  have r : Seq [oldSeed] ChainTail.ranged := Alpha.convert c.first.second (by decide +kernel)
  have i := (Seq.mp.liftTree (Alpha.sound 64 OpenB.iteration ChainTail.iteration
    (by decide +kernel))).mp c.second.second.second.second
  exact (Seq.pair h.first.second.second.first (Seq.pair h.first.second.second.second.first
    (Seq.pair s (Seq.pair (z.mp t) (Seq.pair r (Seq.pair i (Seq.pair u f))))))).intro.proof

private def qMotion (j : Nat) := conj (ex 34 (conj (query j 26 34) (mem 26 34)))
  (all 20 (imp (mem 20 26) (query j 20 20)))
private def firstClaim (j : Nat) := all 24 (imp (vacuous 24)
  (all 26 (imp (query 51 24 26) (qMotion j))))
private def firstCtx := [query 51 24 26,vacuous 24,IndexCut.agrees,firstData]
private def firstStep := conj (succAt 24 32) (ChainTail.link 24 32 33 34)

private def firstValue : Seq firstCtx (qMotion 5) := by
  have h : Seq firstCtx firstData := Seq.top.weak.weak.weak
  have a : Seq firstCtx IndexCut.agrees := Seq.top.weak.weak
  have e := a.spec.spec.first.mp Seq.top
  have x : Seq firstCtx (iff (mem 24 0) (imp (neg (mem 24 31)) (eq 24 31))) :=
    h.first.inst 24 (by decide)
  have y : Seq firstCtx (iff (mem 24 6) (imp (neg (mem 24 0)) (eq 24 0))) :=
    h.second.first.inst 24 (by decide)
  have i := x.second.mp (Seq.intro (Seq.boom e.first.weak Seq.top))
  have l := y.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have z := h.second.second.first
  have data := h.second.second.second
  have r := data.second
  have d : Seq firstCtx (imp (vacuous 8) (imp (vacuous 24) (eq 8 24))) :=
    (Seq.mp.liftTree (Tree.generalize 4 emptyUnique)).inst 24 (by decide)
  have j : Seq firstCtx (query 7 24 9) := eqMove ((d.mp z.first).mp Seq.top.weak) z.second (by decide)
  have un : Seq firstCtx (Coordinate.singleAt 7 24) := (data.first.inst 24 (by decide)).mp l
  have same : Seq firstCtx (eq 9 26) := (((un.inst 9 (by decide)).inst 26 (by decide)).mp j).mp e.second
  have f : Seq firstCtx (all 20 (imp (mem 20 26) (query 5 20 20))) :=
    eqMove same r.second.second.second (by decide)
  have s : Seq firstCtx (imp (mem 34 1) (imp (query 5 26 34) (mem 26 34))) :=
    eqMove same (r.second.second.first.inst 34 (by decide)) (by decide)
  have t : Seq firstCtx (imp (query 7 32 34) (mem 34 1)) :=
    (r.first.inst 32 (by decide)).inst 34 (by decide)
  have witnesses : Seq firstCtx (Height.block [32,33,34] firstStep) :=
    (r.second.first.inst 24 (by decide)).mp i
  have b : Seq (firstStep::firstCtx) firstStep := Seq.top
  have v : Seq firstCtx (imp (query 7 24 33) (imp (query 7 24 26) (eq 33 26))) :=
    (un.inst 33 (by decide)).inst 26 (by decide)
  have idn := (v.weak.mp b.second.first).mp e.second.weak
  have g : Seq (firstStep::firstCtx) (query 5 26 34) :=
    eqMove idn b.second.second.second (by decide)
  have lt := (s.weak.mp (t.weak.mp b.second.second.first)).mp g
  have w := Seq.witness 34 (Seq.pair g lt)
  exact Seq.pair ((Height.unpack [32,33,34] w (by decide +kernel)).intro.mp witnesses) f

private def initialRule (p a : Formula) (j : Nat) := imp p (imp a (firstClaim j))
private def oldMotion := initialRule oldSeed IndexCut.agrees 5
private def newMotion := initialRule qSeed qPrefix 86
private def oldClosed := DirectRules.quantify (30 :: oldNames) oldMotion
private def newClosed := DirectRules.quantify (0 :: CopySeed.names) newMotion

private theorem initialNames : FastAlpha.agrees 256 oldClosed newClosed := by decide +kernel

private def oldInitial : Tree oldMotion := by
  have a := Seq.gen 26 firstValue.intro (motionFresh (by decide +kernel))
  have b := Seq.gen 24 a.intro (motionFresh (by decide +kernel))
  have q : Seq [oldSeed] firstData := ⟨firstSource⟩
  exact ((Seq.mp.liftTree b.intro.intro.proof).mp q).intro.proof

private def newInitial : Tree newMotion := by
  have x : Tree oldClosed := generalizePoints oldInitial (30 :: oldNames)
  have y : Tree newClosed := Tree.mp (FastAlpha.convert 256 oldClosed newClosed initialNames) x
  exact openPoints (p:=newMotion) (0 :: CopySeed.names) y

def entryRule {Γ : List Formula} : Seq Γ (all 20 (all 21 (all 22
    (iff (query 20 21 22) (edge 20 21 22))))) :=
  Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))

def motionAt (a : Nat) := conj (ex 18 (conj (edge 86 a 18) (mem a 18)))
  (all 17 (imp (mem 17 a) (edge 86 17 17)))
def firstMotion := all 4 (imp (vacuous 4) (all 16 (imp (edge 51 4 16) (motionAt 16))))
private def edgeClaim := all 24 (imp (vacuous 24) (all 26 (imp (edge 51 24 26)
  (conj (ex 34 (conj (edge 86 26 34) (mem 26 34)))
    (all 20 (imp (mem 20 26) (edge 86 20 20)))))))

private def graphInitial : Rule (firstClaim 86) firstMotion := by
  let Γ := [edge 51 24 26,vacuous 24,firstClaim 86]
  have h : Seq Γ (firstClaim 86) := Seq.top.weak.weak
  have e := entryRule (Γ:=Γ)
  have u : Seq Γ (iff (query 51 24 26) (edge 51 24 26)) :=
    ((e.inst 51 (by decide)).inst 24 (by decide)).inst 26 (by decide)
  have k := (h.spec.mp Seq.top.weak).spec.mp (u.second.mp Seq.top)
  have j := e.inst 86 (by decide)
  have t : Seq Γ (iff (query 86 26 34) (edge 86 26 34)) :=
    (j.inst 26 (by decide)).inst 34 (by decide)
  have s : Seq Γ (iff (query 86 20 20) (edge 86 20 20)) :=
    (j.inst 20 (by decide)).inst 20 (by decide)
  have a : Seq Γ (ex 34 (conj (edge 86 26 34) (mem 26 34))) := by
    apply Seq.obtainEx k.first _ (motionFresh (by decide)) (by decide)
    exact Seq.witness 34 (Seq.pair (t.first.weak.mp Seq.top.first) Seq.top.second)
  have b := Seq.gen 20 (Seq.intro (s.first.weak.mp (k.second.spec.weak.mp Seq.top)))
    (motionFresh (by decide))
  have d := Seq.gen 26 (Seq.pair a b).intro (motionFresh (by decide))
  have w : Seq [firstClaim 86] edgeClaim := Seq.gen 24 d.intro (motionFresh (by decide))
  exact ((Seq.mp.liftTree (Alpha.sound 64 edgeClaim firstMotion (by decide +kernel))).mp w).intro.proof

def strictFirst : Rule seed (imp prefixU firstMotion) := by
  let Γ := [prefixU,seed]
  have h : Seq Γ seed := Seq.top.weak
  have q := ((Seq.mp.liftTree newInitial).mp ((Seq.mp.liftTree CopySeed.reverse).mp h)).mp
    ((Seq.mp.liftTree queryPrefix).mp Seq.top)
  exact ((Seq.mp.liftTree graphInitial).mp q).intro.intro.proof

#check strictFirst
#print axioms strictFirst
end LTF.C.Hilbert.C2.Geometry
