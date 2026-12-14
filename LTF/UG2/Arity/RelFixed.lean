import LTF.UG2.Arity.RelIntervals

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelFixed.lean. -/
/-! The least pre-fixed interval is a fixed point. This argument uses
only monotonicity in the first input and antitonicity in the second. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth

def env := conj natural language
def context := conj env (bounds 30 67)
def mono (a b c x y z : Nat) := imp (step a b c) (imp (step x y z)
  (imp (le a b x y) (sub c z)))
abbrev Supply := Rule context (ex 88 (step 86 87 88))
abbrev Monotone := Rule language (mono 86 87 88 89 90 91)

private def orderRule (m : Monotone) :=
  Tree.generalize 86 (Tree.generalize 87 (Tree.generalize 88
    (Tree.generalize 89 (Tree.generalize 90 (Tree.generalize 91 m)))))

private def first := advance 80 81 82 83
private def second := advance 82 83 84 85
private def build := [first,limitData,env]

private def decreases (m : Monotone) : Seq build (le 82 83 80 81) := by
  have h : Seq build env := Seq.top.weak.weak
  have d : Seq build limitData := Seq.top.weak
  have a : Seq build first := Seq.top
  have r := (Seq.mp.liftTree belowAll).mp d
  have k := (r.spec.spec.spec.spec.weak.mp Seq.top)
  let Γ := box::build
  have b : Seq Γ box := Seq.top
  have u : Seq Γ (imp language (mono 80 81 82 60 61 62)) :=
    ((((((Seq.mp.liftTree (orderRule m)).inst 80 (by decide +kernel)).inst 81 (by decide +kernel)).inst
      82 (by decide +kernel)).inst 60 (by decide +kernel)).inst 61 (by decide +kernel)).inst 62 (by decide +kernel)
  have v : Seq Γ (imp language (mono 61 60 63 81 80 83)) :=
    ((((((Seq.mp.liftTree (orderRule m)).inst 61 (by decide +kernel)).inst 60 (by decide +kernel)).inst
      63 (by decide +kernel)).inst 81 (by decide +kernel)).inst 80 (by decide +kernel)).inst 83 (by decide +kernel)
  have x := (((u.mp h.second.weak).mp a.first.weak).mp b.first.first).mp k
  have y := (((v.mp h.second.weak).mp b.first.second).mp a.second.weak).mp (Seq.pair k.second k.first)
  have i := Seq.gen 0 (Seq.intro (b.second.first.spec.weak.mp (x.spec.weak.mp Seq.top)))
    (clearSlots (by decide +kernel))
  have j := Seq.gen 0 (Seq.intro (y.spec.weak.mp (b.second.second.spec.weak.mp Seq.top)))
    (clearSlots (by decide +kernel))
  have t := Seq.gen 62 (Seq.gen 63 (Seq.pair i j).intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))
  have z := Seq.gen 60 (Seq.gen 61 t (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (((Seq.mp.liftTree greatest).mp d).mp a).mp z

private def equality : Tree (all 86 (all 87 (imp (sub 86 87) (imp (sub 87 86) (eq 86 87))))) := by
  let Γ := [sub 87 86,sub 86 87]
  have u : Seq Γ (sub 86 87) := Seq.top.weak
  have v : Seq Γ (sub 87 86) := Seq.top
  have h : Seq Γ (imp (all 2 (iff (mem 2 86) (mem 2 87))) (eq 86 87)) :=
    ((Seq.ax .ext).inst 86 (by decide)).inst 87 (by decide)
  have a := Seq.gen 0 (Seq.pair u.spec v.spec) (clearSlots (by decide))
  exact Tree.generalize 86 (Tree.generalize 87 (h.mp (Alpha.convert a (by decide))).intro.intro.proof)

private def stable (m : Monotone) : Seq (second::build) (fixed 80 81) := by
  let Γ := second::build
  have h : Seq Γ env := Seq.top.weak.weak.weak
  have d : Seq Γ limitData := Seq.top.weak.weak
  have a : Seq Γ first := Seq.top.weak
  have b : Seq Γ second := Seq.top
  have k : Seq Γ (le 82 83 80 81) := (decreases m).weak
  have u : Seq Γ (imp language (mono 82 83 84 80 81 82)) :=
    ((((((Seq.mp.liftTree (orderRule m)).inst 82 (by decide +kernel)).inst 83 (by decide +kernel)).inst
      84 (by decide +kernel)).inst 80 (by decide +kernel)).inst 81 (by decide +kernel)).inst 82 (by decide +kernel)
  have v : Seq Γ (imp language (mono 81 80 83 83 82 85)) :=
    ((((((Seq.mp.liftTree (orderRule m)).inst 81 (by decide +kernel)).inst 80 (by decide +kernel)).inst
      83 (by decide +kernel)).inst 83 (by decide +kernel)).inst 82 (by decide +kernel)).inst 85 (by decide +kernel)
  have x := (((u.mp h.second).mp b.first).mp a.first).mp k
  have y := (((v.mp h.second).mp a.second).mp b.second).mp (Seq.pair k.second k.first)
  have t := (Seq.mp.liftTree belowAll).mp d
  have r : Seq Γ (imp (prefixed 82 83 84 85) (le 80 81 82 83)) :=
    ((((t.inst 82 (by decide +kernel)).inst 83 (by decide +kernel)).inst 84
      (by decide +kernel)).inst 85 (by decide +kernel))
  have w := r.mp (Seq.pair b (Seq.pair x y))
  have l : Seq Γ (imp (sub 82 80) (imp (sub 80 82) (eq 82 80))) :=
    ((Seq.mp.liftTree equality).inst 82 (by decide)).inst 80 (by decide)
  have g : Seq Γ (imp (sub 83 81) (imp (sub 81 83) (eq 83 81))) :=
    ((Seq.mp.liftTree equality).inst 83 (by decide)).inst 81 (by decide)
  have c : Seq Γ (advance 80 81 80 83) := eqMove ((l.mp k.first).mp w.first) a (by decide +kernel)
  exact eqMove ((g.mp w.second).mp k.second) c (by decide +kernel)

def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 112 p q e)).mp d

private def supplyRule (s : Supply) :=
  Tree.generalize 86 (Tree.generalize 87 s)

/-- Construct each successor separately so that the substitution and
alpha-conversion certificates are checked with the default elaboration budget. -/
private def value82 (s : Supply) : Seq [context] (ex 82 (step 80 81 82)) := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (imp context (ex 88 (step 80 81 88))) :=
    ((Seq.mp.liftTree (supplyRule s)).inst 80 (by decide +kernel)).inst 81 (by decide +kernel)
  exact align (f.mp h) (by decide +kernel)

private def value83 (s : Supply) : Seq [context] (ex 83 (step 81 80 83)) := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (imp context (ex 88 (step 81 80 88))) :=
    ((Seq.mp.liftTree (supplyRule s)).inst 81 (by decide +kernel)).inst 80 (by decide +kernel)
  exact align (f.mp h) (by decide +kernel)

private def value84 (s : Supply) : Seq [context] (ex 84 (step 82 83 84)) := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (imp context (ex 88 (step 82 83 88))) :=
    ((Seq.mp.liftTree (supplyRule s)).inst 82 (by decide +kernel)).inst 83 (by decide +kernel)
  exact align (f.mp h) (by decide +kernel)

private def value85 (s : Supply) : Seq [context] (ex 85 (step 83 82 85)) := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (imp context (ex 88 (step 83 82 88))) :=
    ((Seq.mp.liftTree (supplyRule s)).inst 83 (by decide +kernel)).inst 82 (by decide +kernel)
  exact align (f.mp h) (by decide +kernel)

private def firstExists (s : Supply) : Seq [context] (Height.block [82,83] first) := by
  apply Seq.obtainEx (value82 s) _ (clearSlots (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx (value83 s).weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
  exact Seq.witness 82 (Seq.witness 83 (Seq.pair Seq.top.weak Seq.top))

private def secondExists (s : Supply) : Seq [context] (Height.block [84,85] second) := by
  apply Seq.obtainEx (value84 s) _ (clearSlots (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx (value85 s).weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
  exact Seq.witness 84 (Seq.witness 85 (Seq.pair Seq.top.weak Seq.top))

private def consecutive (s : Supply) : Rule context
    (conj (Height.block [82,83] first) (Height.block [84,85] second)) :=
  (Seq.pair (firstExists s) (secondExists s)).intro.proof

def fixedPoint (s : Supply) (m : Monotone) : Rule env (Height.block [80,81] (fixed 80 81)) := by
  have h : Seq [limitData,env] limitData := Seq.top
  have k := (Seq.mp.liftTree (consecutive s)).mp (Seq.pair Seq.top.weak h.first)
  have a := Height.unpack [84,85] (stable m) (by decide +kernel)
  have t : Seq build (fixed 80 81) := a.intro.mp k.second.weak
  have u := (Height.unpack [82,83] t (by decide +kernel)).intro.mp k.first
  have v := Seq.witness 80 (Seq.witness 81 u)
  have z := Height.unpack [67,80,81] v (by decide +kernel)
  exact (z.intro.mp (Seq.mp.liftTree limitsExist)).intro.proof

end Truth
end LTF.UG2.Arity
