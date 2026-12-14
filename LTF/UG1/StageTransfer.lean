import LTF.UG1.StageSource
import LTF.UG1.Fixed

/-! A single finite formula tests the existence of a hierarchy. Its two
parameters are the height and the purported value, never the whole graph.
The graph witness on the left must itself belong to the source. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Limit (fresh)
set_option maxRecDepth 16384

open U1.Geometry (restricted)
open Compare (localStage closedUnder)

namespace Image
private def lookup (i : Nat) : List (Nat × Nat) → Nat
  | [] => i
  | (a,b)::xs => if i = a then b else lookup i xs

private def normalize (ρ : List (Nat × Nat)) (n : Nat) : Formula → Formula
  | .eq i j => eq (lookup i ρ) (lookup j ρ)
  | .mem i j => mem (lookup i ρ) (lookup j ρ)
  | .neg p => neg (normalize ρ n p)
  | .imp p q => imp (normalize ρ n p) (normalize ρ n q)
  | .all i p => all n (normalize ((i,n)::ρ) (n+1) p)


private def sentence := normalize [] 102 (stage 100 101)
private def hypothesis := ((Fixed.context.change 3 84).change 4 85).change 5 86
def graphs := conj (query 86 60 62) (query 86 61 64)
def readings := iff (Fixed.Rel (stage 60 61) 84) (Fixed.Rel (stage 62 64) 85)
private def trial := imp hypothesis (imp graphs readings)
private def general := all 3 (all 4 (all 5 (all 31 (all 32 (all 41 (all 42
  (Fixed.target sentence)))))))
private def expected := all 84 (all 85 (all 86 (all 60 (all 61 (all 62 (all 64 trial))))))

private theorem admissible : Fixed.check [100,101] sentence = true := by decide +kernel

private def checked : Tree general :=
  .generalize _ (.generalize _ (.generalize _ (.generalize _ (.generalize _
    (.generalize _ (.generalize _ (Fixed.move sentence admissible)))))))

/- Keep each normalization certificate independent. In particular, the
large elementarity context is not checked again inside either reading.
The seven exterior binders have the fixed normal names 256 through 262. -/
private def rename (ρ : Nat → Nat) (i n x : Nat) := if x = i then n else ρ x
private def oldNames :=
  rename (rename (rename (rename (rename (rename (rename id 3 256) 4 257)
    5 258) 31 259) 32 260) 41 261) 42 262
private def newNames :=
  rename (rename (rename (rename (rename (rename (rename id 84 256) 85 257)
    86 258) 60 259) 61 260) 62 261) 64 262
private def relocated (p : Formula) := ((p.change 3 84).change 4 85).change 5 86

private theorem congrFormula (f : Formula → Formula → Formula)
    {p q r s : Formula} (a : p = q) (b : r = s) : f p r = f q s := by
  cases a
  cases b
  rfl

private theorem normalizeLow :
    FastAlpha.norm 263 oldNames (Endpoint.trans 3) =
      FastAlpha.norm 263 newNames (relocated (Endpoint.trans 3)) := by
  decide +kernel

private theorem normalizeHigh :
    FastAlpha.norm 263 oldNames (Endpoint.trans 4) =
      FastAlpha.norm 263 newNames (relocated (Endpoint.trans 4)) := by
  decide +kernel

private theorem normalizeElementary :
    FastAlpha.norm 263 oldNames OpenB.elementary =
      FastAlpha.norm 263 newNames (relocated OpenB.elementary) := by
  decide +kernel

private theorem normalizeHypothesis :
    FastAlpha.norm 263 oldNames Fixed.context =
      FastAlpha.norm 263 newNames hypothesis :=
  congrFormula conj normalizeLow (congrFormula conj normalizeHigh normalizeElementary)

private theorem normalizeGraphs :
    FastAlpha.norm 263 oldNames Coordinate.graphs =
      FastAlpha.norm 263 newNames graphs := by
  decide +kernel

private theorem normalizeLeft :
    FastAlpha.norm 263 oldNames (((Fixed.Rel sentence 3).change 100 31).change 101 32) =
      FastAlpha.norm 263 newNames (Fixed.Rel (stage 60 61) 84) := by
  decide +kernel

private theorem normalizeRight :
    FastAlpha.norm 263 oldNames (((Fixed.Rel sentence 4).change 100 41).change 101 42) =
      FastAlpha.norm 263 newNames (Fixed.Rel (stage 62 64) 85) := by
  decide +kernel

private theorem normalizeReadings :
    FastAlpha.norm 263 oldNames
        (iff (((Fixed.Rel sentence 3).change 100 31).change 101 32)
          (((Fixed.Rel sentence 4).change 100 41).change 101 42)) =
      FastAlpha.norm 263 newNames readings :=
  congrFormula iff normalizeLeft normalizeRight

private theorem normalizeBody :
    FastAlpha.norm 263 oldNames (Fixed.target sentence) =
      FastAlpha.norm 263 newNames trial :=
  congrFormula imp normalizeHypothesis (congrFormula imp normalizeGraphs normalizeReadings)

private theorem normalizeAll :
    FastAlpha.norm 256 id general = FastAlpha.norm 256 id expected :=
  congrArg (fun p => all 256 (all 257 (all 258 (all 259 (all 260 (all 261
    (all 262 p))))))) normalizeBody

private theorem generalBound : general.bound ≤ 256 := by decide +kernel
private theorem expectedBound : expected.bound ≤ 256 := by decide +kernel

private theorem selectionNames : FastAlpha.agrees 256 general expected :=
  ⟨generalBound,expectedBound,normalizeAll⟩

private def selection : Tree (imp general expected) :=
  FastAlpha.convert 256 general expected selectionNames

private def selected : Tree trial := by
  have d : Seq [] expected := ⟨selection.mp checked⟩
  exact d.spec.spec.spec.spec.spec.spec.spec.proof

def compare : Rule restricted (imp graphs readings) := by
  have k : Seq [restricted] hypothesis := ⟨Fixed.contextHere⟩
  exact ((Seq.mp.liftTree selected).mp k).intro.proof

def domainTest := all 69 (imp (mem 69 82) (transitive 69))
def trans : Rule restricted domainTest := by
  have h : Seq [restricted] restricted := Seq.top
  have t : Seq [restricted] domainTest :=
    Alpha.convert h.first.first.second.first.first.first.second.first (by decide +kernel)
  exact t.intro.proof

def equality := Tree.generalize 90 (Tree.generalize 91 (Tree.generalize 92 unique))
def origin := conj (mem 60 82) (stage 60 61)
def info := conj (mem 61 84) (Fixed.Rel (stage 60 61) 84)

private def localize : Rule restricted (imp origin info) := by
  let found := conj (mem 66 84) (localStage 84 60 66)
  let Γ := [found,origin,restricted]
  have h : Seq Γ restricted := Seq.top.weak.weak
  have t : Seq Γ origin := Seq.top.weak
  have d : Seq Γ found := Seq.top
  have r : Seq Γ (imp (mem 60 82) (transitive 60)) :=
    ((Seq.mp.liftTree trans).mp h).inst 60 (by decide +kernel)
  have k : Seq Γ (imp (conj (transitive 60) (conj (stage 60 66) (stage 60 61))) (eq 66 61)) :=
    (((Seq.mp.liftTree equality).inst 60 (by decide +kernel)).inst 66 (by decide +kernel)).inst 61 (by decide +kernel)
  have s : Seq Γ (stage 60 66) := by
    apply Seq.obtainEx d.second _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 52 Seq.top.second
  have e := k.mp (Seq.pair (r.mp t.first) (Seq.pair s t.second))
  have a : Seq Γ (localStage 84 60 61) := eqMove e d.second (by decide +kernel)
  have u : Seq Γ (imp (closedUnder 84)
      (imp (localStage 84 60 61) (Fixed.Rel (stage 60 61) 84))) :=
    (Seq.mp.liftTree (Tree.generalize 30 Compare.enter)).inst 84 (by decide +kernel)
  have b := (u.mp ((Seq.mp.liftTree bothClosed).mp h).first).mp a
  have g : Seq [origin,restricted] source :=
    ((Seq.mp.liftTree getSmall).mp Seq.top.weak).mp Seq.top.first
  have x : Seq [origin,restricted] (ex 66 found) := Limit.fastRename g (by decide +kernel)
  have w : Seq [origin,restricted] info :=
    Seq.obtainEx x (Seq.pair (eqMove e d.first rfl) b) (fresh (by decide +kernel)) (by decide +kernel)
  exact w.intro.intro.proof

def total := Coordinate.total 86 84
def rangeBound := all 36 (all 37 (imp (query 86 36 37) (mem 37 85)))

def maps : Rule restricted (conj total rangeBound) := by
  have h : Seq [restricted] restricted := Seq.top
  have m := h.first.first.second.second.first.first
  have a : Seq [restricted] total := Limit.fastRename m.first.second (by decide +kernel)
  have b : Seq [restricted] rangeBound := Alpha.convert m.second (by decide +kernel)
  exact (Seq.pair a b).intro.proof

def atTarget : Rule restricted (imp graphs
    (imp (Fixed.Rel (stage 60 61) 84) (stage 62 64))) := by
  let Γ := [Fixed.Rel (stage 60 61) 84,graphs,restricted]
  have h : Seq Γ restricted := Seq.top.weak.weak
  have g : Seq Γ graphs := Seq.top.weak
  have y := (((Seq.mp.liftTree compare).mp h).mp g).first.mp Seq.top
  have r := ((Seq.mp.liftTree maps).mp h).second
  have i : Seq Γ (imp (query 86 60 62) (mem 62 85)) :=
    (r.inst 60 (by decide +kernel)).inst 62 (by decide +kernel)
  have j : Seq Γ (imp (query 86 61 64) (mem 64 85)) :=
    (r.inst 61 (by decide +kernel)).inst 64 (by decide +kernel)
  have u : Seq Γ (imp (closedUnder 85) (imp (conj (mem 62 85) (mem 64 85))
      (imp (Fixed.Rel (stage 62 64) 85) (stage 62 64)))) :=
    (((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 60
      (Tree.generalize 61 Compare.leave)))).inst 85 (by decide +kernel)).inst 62
        (by decide +kernel)).inst 64 (by decide +kernel)
  have a := (u.mp ((Seq.mp.liftTree bothClosed).mp h).second).mp
    (Seq.pair (i.mp g.first) (j.mp g.second))
  exact (a.mp y).intro.intro.intro.proof

def inputs := conj (mem 60 82) (conj (stage 60 61)
  (conj (mem 62 82) (conj (stage 62 63) (query 86 60 62))))

def conclude : Rule restricted (imp inputs (query 86 61 63)) := by
  let Γ := [inputs,restricted]
  have h : Seq Γ restricted := Seq.top.weak
  have d : Seq Γ inputs := Seq.top
  have u := ((Seq.mp.liftTree localize).mp h).mp (Seq.pair d.first d.second.first)
  have q := d.second.second
  have z : Seq Γ (imp (mem 61 84) (ex 37 (conj (query 86 61 37)
      (all 38 (imp (query 86 61 38) (eq 37 38)))))) :=
    ((Seq.mp.liftTree maps).mp h).first.inst 61 (by decide +kernel)
  have v : Seq Γ (ex 37 (query 86 61 37)) := by
    apply Seq.obtainEx (z.mp u.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 Seq.top.first
  have w : Seq Γ (ex 64 (query 86 61 64)) := Alpha.convert v (by decide +kernel)
  have t : Seq Γ (imp (mem 62 82) (transitive 62)) :=
    ((Seq.mp.liftTree trans).mp h).inst 62 (by decide +kernel)
  have k : Seq Γ (imp (conj (transitive 62) (conj (stage 62 64) (stage 62 63))) (eq 64 63)) :=
    (((Seq.mp.liftTree equality).inst 62 (by decide +kernel)).inst 64 (by decide +kernel)).inst 63 (by decide +kernel)
  have x : Seq Γ (query 86 61 63) := by
    apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide +kernel)
    have g := (((Seq.mp.liftTree atTarget).mp h.weak).mp
      (Seq.pair q.second.second.weak Seq.top)).mp u.second.weak
    have e := k.weak.mp (Seq.pair (t.mp q.first).weak (Seq.pair g q.second.first.weak))
    exact eqMove e (Seq.top (p := query 86 61 64)) (by decide +kernel)
  exact x.intro.intro.proof

end Image

def images := all 60 (all 61 (all 62 (all 63 (imp Image.inputs (query 86 61 63)))))

def transfer : Rule restricted images := by
  have d : Seq [restricted] (imp Image.inputs (query 86 61 63)) := ⟨Image.conclude⟩
  have a := Seq.gen 63 d (fresh (by decide +kernel))
  have b := Seq.gen 62 a (fresh (by decide +kernel))
  have c := Seq.gen 61 b (fresh (by decide +kernel))
  exact (Seq.gen 60 c (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Stage
