import LTF.C.PoolSeparation
import LTF.C.HeightGraph

/-!
# Height qualification of a bounded pool

Each representative with a value at gamma must have that value in A.
Every representative that does not act identically on D must have such
a value. A separate filter can further restrict these graphs.

We project the height qualification while the graph still has slot 0.
In particular we never substitute slot 38 into Coordinate.total, which
has its own binder 38.
-/
namespace LTF.C.Hilbert.PoolHeights
open Formula
open Descent (I A edge)
open Height (D F K gamma pool describes memberOfValue tests inSquare)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def idAt (g : Nat) := TraceExistence.idMap.change F g
def bounded (g : Nat) := all 2 (imp (edge g gamma 2) (mem 2 A))
def hasValue (g : Nat) := ex 2 (edge g gamma 2)
def height (g : Nat) := conj (bounded g) (imp (neg (idAt g)) (hasValue g))
def policy (p : Formula) := conj (height 0) p
def law (p : Formula) := PoolSeparation.law (policy p)
def admission (p : Formula) := PoolSeparation.admission (policy p)
def plain := eq 0 0

theorem names : PoolSeparation.Names (policy plain) := by
  constructor <;> decide +kernel

def qualified := all 0 (imp (mem 0 pool) (height 0))

def project (p : Formula) : Tree (imp (law p) qualified) := by
  have h : Seq [law p] (law p) := Seq.top
  have t := (Seq.mp.liftTree (PoolSeparation.members (policy p))).mp h
  have r : Seq [law p] (imp (mem 0 pool) (height 0)) :=
    Seq.intro (t.spec.weak.mp Seq.top).second.first
  exact (Seq.gen 0 r (by simp [Fresh,law,PoolSeparation.law,occurs])).intro.proof

def onIdentity : Tree (imp TraceUnit.identity
    (imp (idAt F) (describes D I F))) := by
  let Γ := [idAt F,TraceUnit.identity]
  have i : Seq Γ TraceUnit.identity := Seq.top.weak
  have a : Seq Γ (idAt F) := Seq.top
  have b : Seq Γ TraceExistence.idMap := by
    simpa only [idAt,change_same] using a
  have v := (Seq.mp.liftTree TraceExistence.evaluate).mp b
  have d : Seq Γ (describes D I F) := by
    apply Seq.gen 15 _ (fr (by decide +kernel))
    apply Seq.gen 16 _ (fr (by decide +kernel))
    apply Seq.intro
    have s : Seq (inSquare D::Γ) (iff (Height.cell I) (mem 16 15)) :=
      i.weak.spec.spec.mp Seq.top
    have t : Seq (inSquare D::Γ) (iff (memberOfValue F) (mem 16 15)) :=
      v.weak.spec.spec.mp Seq.top
    exact Seq.pair (Seq.intro (t.second.weak.mp (s.first.weak.mp Seq.top)))
      (Seq.intro (s.second.weak.mp (t.first.weak.mp Seq.top)))
  exact d.intro.intro.proof

def bound : Tree (imp qualified HeightGraph.bounded) := by
  have h : Seq [qualified] qualified := Seq.top
  have c : Seq [qualified] (imp (mem K pool) (height K)) :=
    h.inst K (by decide +kernel)
  have d : Seq [qualified] (imp (mem K pool) (bounded K)) :=
    Seq.intro (c.weak.mp Seq.top).first
  exact (Seq.gen K d (fr (by decide +kernel))).intro.proof

def reaches : Tree (imp qualified (imp TraceUnit.identity HeightGraph.reaches)) := by
  let Γ := [neg (describes D I F),mem F pool,TraceUnit.identity,qualified]
  have h : Seq Γ qualified := Seq.top.weak.weak.weak
  have i : Seq Γ TraceUnit.identity := Seq.top.weak.weak
  have v : Seq Γ (imp (mem F pool) (height F)) := h.inst F (by decide +kernel)
  have k := (Seq.mp.liftTree onIdentity).mp i
  have n : Seq Γ (neg (idAt F)) :=
    Seq.deny (k.weak.mp Seq.top) Seq.top.weak
  have a := (v.mp Seq.top.weak).second.mp n
  exact (Seq.gen F a.intro.intro (fr (by decide +kernel))).intro.intro.proof

def goal := imp (mem gamma A) (imp TraceUnit.identity HeightGraph.poolFacts)

def fromQualified : Tree (imp qualified goal) := by
  let Γ := [TraceUnit.identity,mem gamma A,qualified]
  have h : Seq Γ qualified := Seq.top.weak.weak
  have b := (Seq.mp.liftTree bound).mp h
  have r := ((Seq.mp.liftTree reaches).mp h).mp Seq.top
  have a : Seq Γ HeightGraph.poolFacts :=
    Seq.pair Seq.top.weak (Seq.pair b r)
  exact a.intro.intro.intro.proof

def deriveWith (p : Formula) : Tree (imp (law p) goal) := by
  have h : Seq [law p] (law p) := Seq.top
  have u := (Seq.mp.liftTree (project p)).mp h
  exact ((Seq.mp.liftTree fromQualified).mp u).intro.proof

def derive : Tree (imp (law plain) (imp (mem gamma A)
    (imp TraceUnit.identity HeightGraph.poolFacts))) :=
  deriveWith plain

/-- Preserve the exact chosen bound and pool, including the implication
from the two admission checks to RankTable.admissible. -/
def selected (p : Formula) := ex 63 (ex pool
  (conj (PoolSeparation.output (policy p)) goal))

def selectWith (p : Formula) (n : PoolSeparation.Names (policy p)) :
    Tree (imp PoolSeparation.input (selected p)) := by
  have a : Seq [PoolSeparation.input] (PoolSeparation.selected (policy p)) :=
    (Seq.mp.liftTree (PoolSeparation.refinePool (policy p) n)).mp Seq.top
  have d : Seq [PoolSeparation.input] (selected p) := by
    apply Seq.obtainEx a _ (fr (by decide)) (by simp [selected,ex,occurs])
    apply Seq.obtainEx Seq.top _
      (Fresh.cons (fr (by decide)) (by simp [ex,occurs]))
      (by simp [selected,ex,occurs])
    let w := PoolSeparation.output (policy p)
    have s : Seq [w,ex pool w,PoolSeparation.input] w := Seq.top
    have r := (Seq.mp.liftTree (deriveWith p)).mp s.second.first
    exact Seq.witness 63 (Seq.witness pool (Seq.pair s r))
  exact d.intro.proof

def selectPool : Tree (imp PoolSeparation.input (selected plain)) :=
  selectWith plain names

def tape : Checked (imp (law plain) goal) := compile derive
def selectedTape : Checked (imp PoolSeparation.input (selected plain)) := compile selectPool

#check tape
#print axioms tape
#check selectedTape
#print axioms selectedTape
end LTF.C.Hilbert.PoolHeights
