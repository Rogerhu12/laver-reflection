import LTF.U1.Geometry
import LTF.U1.Adjunction
import LTF.C.MemberTest

/-! G42. The segment and the point are two parameters of the same
source assignment. Each code is read in both structures at the same
length, with the same syntax set. -/
namespace LTF.UG4.Transfer
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open EntryCanon (query)
open Coordinate (name index graphs inDomain)
open AtomicClause (maps bundle num comparison)
open Descent (edge)

set_option maxRecDepth 8192

def triple := conj SlotPair.two (conj (succAt 23 6) index)
def source := conj (maps 10 6 3) (name 10 31 32)
def target := conj (maps 11 6 4) (name 11 41 42)
def named := conj num (conj triple source)
def tupleNames := [20,21,23,6,10]
abbrev Assignment := Rule inDomain (Height.block tupleNames named)

def levels := conj (Endpoint.trans 3) (Endpoint.trans 4)
def data := conj levels (conj triple (conj source (conj target
  (conj AtomicClause.lang (conj AtomicClause.sat₀ AtomicClause.sat₁)))))

/-- Each side evaluates a *single shared* code on its own assignment.
The test input contains no map, transported tuple law or agreement. -/
def codeFor (p q : Formula) := ex 22 (conj (mem 22 7)
  (conj (iff (query 8 22 10) p) (iff (query 9 22 11) q)))
def cell := codeFor (edge 32 31 31) (edge 42 41 41)
def clear := codeFor (Right.earlier 32 31) (Right.earlier 42 41)
abbrev CellTest := Rule data cell
abbrev ClearTest := Rule data clear

def result (a s b t : Nat) :=
  conj (imp (edge s a a) (edge t b b))
    (imp (Right.earlier s a) (Right.earlier t b))

private def compare {p q : Formula}
    (fp : p.occurs 22 = false) (fq : q.occurs 22 = false) :
    Rule (codeFor p q) (imp AtomicClause.agreement (imp p q)) := by
  let row := conj (mem 22 7) (conj (iff (query 8 22 10) p) (iff (query 9 22 11) q))
  have h : Seq [row] row := Seq.top
  have u : Seq [p,AtomicClause.agreement,row] AtomicClause.agreement := Seq.top.weak
  have x := h.second.first.second.weak.weak.mp (Seq.top :
    Seq [p,AtomicClause.agreement,row] p)
  have y := (u.spec.mp h.first.weak.weak).first.mp x
  exact forgetOne 22 (by simp [occurs,fp,fq,show AtomicClause.agreement.occurs 22 = false
    from by decide]) (h.second.second.first.weak.weak.mp y).intro.intro.intro.proof

def basis := conj levels (conj (maps 5 3 4) (conj graphs inDomain))
private def ctx := [comparison,bundle,named,basis]

private def transferAt (c : CellTest) (d : ClearTest) : Seq ctx (result 31 32 41 42) := by
  have w : Seq ctx comparison := Seq.top
  have b : Seq ctx bundle := Seq.top.weak
  have h : Seq ctx named := Seq.top.weak.weak
  have a : Seq ctx basis := Seq.top.weak.weak.weak
  have s := h.second.second
  have g := a.second.second
  have v : Seq ctx (name 11 41 42) :=
    (((((((Seq.mp.liftTree Coordinate.move).mp s.first.first.second).mp
      a.second.first.first.second).mp w.second.first).mp h.second.first.second.second).mp
      g.second).mp s.second).mp g.first
  have z : Seq ctx data := Seq.pair a.first (Seq.pair h.second.first
    (Seq.pair s (Seq.pair (Seq.pair w.first v)
      (Seq.pair b.first (Seq.pair b.second.first b.second.second.first)))))
  have p := (Seq.mp.liftTree c).mp z
  have q := (Seq.mp.liftTree d).mp z
  have v₀ := (Seq.mp.liftTree (compare (p := edge 32 31 31)
    (q := edge 42 41 41) (by decide) (by decide))).mp p
  have v₁ := (Seq.mp.liftTree (compare (p := Right.earlier 32 31)
    (q := Right.earlier 42 41) (by decide) (by decide))).mp q
  exact Seq.pair (v₀.mp w.second.second) (v₁.mp w.second.second)

private def withTruth (c : CellTest) (d : ClearTest) :
    Seq [bundle,named,basis] (result 31 32 41 42) := by
  have h : Seq [bundle,named,basis] bundle := Seq.top
  have n : Seq [bundle,named,basis] named := Seq.top.weak
  have w := ((Seq.mp.liftTree Quantified.agree).mp h).spec.mp n.second.second.first
  exact (Height.unpack [11] (transferAt c d) (by decide +kernel)).intro.mp w

private def useTruth (c : CellTest) (d : ClearTest) :
    Rule (conj basis AtomicClause.tested)
      (imp (Height.block tupleNames named) (result 31 32 41 42)) := by
  let k := conj basis AtomicClause.tested
  have h : Seq [named,k] k := Seq.top.weak
  have n : Seq [named,k] named := Seq.top
  have t := h.second.spec.mp n.first
  have u := Height.unpack [7,8,9] (withTruth c d) (by decide)
  have v := (((Seq.mp.liftTree u.intro.intro.intro.proof).mp h.first).mp n).mp t
  exact (Height.unpack tupleNames v (by decide +kernel)).intro.intro.proof

/-- Use the domain clause even for an arbitrary segment edge. -/
private def domain : Rule (conj (maps 5 3 4) graphs) inDomain := by
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  let Γ := [conj (maps 5 3 4) graphs]
  have d : Seq Γ (all 31 (all 32 (imp (maps 5 3 4)
      (imp (query 5 31 32) (mem 31 3))))) :=
    (((Seq.mp.liftTree t).inst 5 (by decide)).inst 3 (by decide)).inst 4 (by decide)
  have a : Seq Γ (conj (maps 5 3 4) graphs) := Seq.top
  have x : Seq Γ (imp (maps 5 3 4) (imp (query 5 31 41) (mem 31 3))) :=
    d.spec.inst 41 (by decide)
  have y : Seq Γ (imp (maps 5 3 4) (imp (query 5 32 42) (mem 32 3))) := by
    have f : Seq Γ (all 31 (all 40 (imp (maps 5 3 4)
        (imp (query 5 31 40) (mem 31 3))))) := Alpha.convert d (by decide)
    exact (f.inst 32 (by decide)).inst 42 (by decide)
  exact (Seq.pair ((x.mp a.first).mp a.second.first)
    ((y.mp a.first).mp a.second.second)).intro.proof

def pairOfEdges (f a s b t : Nat) := conj (edge f a b) (edge f s t)
private def queries : Rule (pairOfEdges 5 31 32 41 42) graphs := by
  have u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  let Γ := [pairOfEdges 5 31 32 41 42]
  have a : Seq Γ (pairOfEdges 5 31 32 41 42) := Seq.top
  have v := (Seq.mp.liftTree (Δ := Γ) u).inst 5 (by decide)
  have x : Seq Γ (iff (query 5 31 41) (edge 5 31 41)) :=
    (v.inst 31 (by decide)).inst 41 (by decide)
  have y : Seq Γ (iff (query 5 32 42) (edge 5 32 42)) :=
    (v.inst 32 (by decide)).inst 42 (by decide)
  exact (Seq.pair (x.second.mp a.first) (y.second.mp a.second)).intro.proof

def pointwise (a : Assignment) (c : CellTest) (d : ClearTest) :
    Rule (conj levels OpenB.elementary)
      (imp (pairOfEdges 5 31 32 41 42) (result 31 32 41 42)) := by
  let Γ := [pairOfEdges 5 31 32 41 42,conj levels OpenB.elementary]
  have h : Seq Γ (conj levels OpenB.elementary) := Seq.top.weak
  have m := ((Seq.mp.liftTree AtomicClause.derive).mp h.second).first
  have g : Seq Γ graphs := (Seq.mp.liftTree queries).mp Seq.top
  have r := (Seq.mp.liftTree domain).mp (Seq.pair m g)
  have z : Seq Γ basis := Seq.pair h.first (Seq.pair m (Seq.pair g r))
  have t : Seq Γ AtomicClause.tested := h.second.second
  exact (((Seq.mp.liftTree (useTruth c d)).mp (Seq.pair z t)).mp
    ((Seq.mp.liftTree a).mp r)).intro.intro.proof

private def onEdges (f : Nat) := all 14 (all 16 (all 32 (all 33
  (imp (pairOfEdges f 14 32 16 33) (result 14 32 16 33)))))

private def edgesAtFive (a : Assignment) (c : CellTest) (d : ClearTest) :
    Rule (conj levels OpenB.elementary) (onEdges 5) := by
  let k := conj levels OpenB.elementary
  have h := (Seq.mp.liftTree (pointwise a c d)).mp (Seq.top : Seq [k] k)
  have fr {i : Nat} (hi : i ≥ 6) (u : levels.occurs i = false) : Fresh i [k] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    have v : OpenB.elementary.occurs i = false := by
      rw [OpenB.elementary,OpenB.read,← occurs_toB,roundtrip]
      exact (LTF.B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded i hi
    simp [k,conj,occurs,u,v]
  have g := Seq.gen 31 (Seq.gen 41 (Seq.gen 32 (Seq.gen 42 h (fr (by decide) (by decide)))
    (fr (by decide) (by decide))) (fr (by decide) (by decide))) (fr (by decide) (by decide))
  exact (Alpha.convert g (q := onEdges 5) (by decide +kernel)).intro.proof

def localLevels := conj (Endpoint.trans 30) (Endpoint.trans 91)

private def low : Rule
    (conj (OpenB.read (LTF.B.EmbeddingFormula.limit (27 : Fin 100)))
      (OpenB.read (LTF.B.EmbeddingFormula.rankStage (27 : Fin 100) 30)))
    (Endpoint.trans 30) := by
  have t : Seq [] (all 1 (all 3 OpenB.levels)) :=
    ⟨.generalize 1 (.generalize 3 OpenB.transitiveDomain)⟩
  have u := (t.inst 27 (by decide +kernel)).inst 30 (by decide +kernel)
  exact Tree.mp (Alpha.sound 64 _ _ (by decide +kernel)) u.proof

private def high : Rule
    (conj (OpenB.read (LTF.B.EmbeddingFormula.limit (90 : Fin 100)))
      (OpenB.read (LTF.B.EmbeddingFormula.rankStage (90 : Fin 100) 91)))
    (Endpoint.trans 91) := by
  have t : Seq [] (all 2 (all 4 OpenB.targetLevels)) :=
    ⟨.generalize 2 (.generalize 4 OpenB.transitiveTarget)⟩
  have u := (t.inst 90 (by decide +kernel)).inst 91 (by decide +kernel)
  exact Tree.mp (Alpha.sound 64 _ _ (by decide +kernel)) u.proof

def context := conj localLevels Geometry.elementarity

def extract : Rule Geometry.system context := by
  have h : Seq [Geometry.system] Geometry.system := Seq.top
  have k : Seq [Geometry.system] Geometry.carrierData :=
    h.first.first.first.first.first.first.first
  have f : Seq [Geometry.system] Geometry.frame := k.first.first
  have r := f.first.first.second
  have s := (Seq.mp.liftTree low).mp (Seq.pair r.first.first r.second.first)
  have t := (Seq.mp.liftTree high).mp (Seq.pair r.first.second.second r.second.second.first)
  exact (Seq.pair (Seq.pair s t) f.second.second.first).intro.proof

private def renamed := ((OpenB.elementary.change 3 30).change 4 91).change 5 53

private def align : Rule Geometry.elementarity renamed :=
  Alpha.sound 128 _ _ (by decide +kernel)

private def adapt : Rule context (conj localLevels renamed) := by
  have h : Seq [context] context := Seq.top
  exact (Seq.pair h.first ((Seq.mp.liftTree align).mp h.second)).intro.proof

private def unrestricted (a : Assignment) (c : CellTest) (d : ClearTest) :
    Rule context (onEdges Right.F) := by
  have t : Seq [] (all 3 (all 4 (all 5
      (imp (conj levels OpenB.elementary) (onEdges 5))))) :=
    ⟨.generalize 3 (.generalize 4 (.generalize 5 (edgesAtFive a c d)))⟩
  have u : Seq [] (imp (conj localLevels renamed) (onEdges Right.F)) :=
    ((t.inst 30 (by decide +kernel)).inst 91 (by decide +kernel)).inst 53 (by decide +kernel)
  exact cut adapt u.proof

private def restrictToSeg : Rule (onEdges Right.F) Diagonal.transport := by
  have h : Seq [onEdges Right.F] (onEdges Right.F) := Seq.top
  have v : Seq [onEdges Right.F] Diagonal.transport := by
    apply Seq.gen 13 _ (Junk.clearSlots (by decide))
    apply Seq.gen 14 _ (Junk.clearSlots (by decide))
    apply Seq.gen 16 _ (Junk.clearSlots (by decide))
    apply Seq.intro
    apply Seq.gen 31 _ (Junk.clearSlots (by decide))
    apply Seq.gen 32 _ (Junk.clearSlots (by decide))
    apply Seq.gen 33 _ (Junk.clearSlots (by decide))
    apply Seq.intro
    exact h.spec.spec.spec.spec.weak.weak.mp (Seq.pair Seq.top.weak Seq.top.second)
  exact v.intro.proof

def transport (a : Assignment) (c : CellTest) (d : ClearTest) :
    Rule Geometry.system Diagonal.transport :=
  cut extract (cut (unrestricted a c d) restrictToSeg)

#check transport
#print axioms extract
#print axioms transport

end LTF.UG4.Transfer
