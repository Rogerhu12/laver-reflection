import LTF.C.SeededTable
import LTF.C.PointLimit

/-! The constructed table can be consumed at the actual guarded indices.
The gap readings and the subsequent use of the table are kept separate
in the residual object formula. -/
namespace LTF.C.Hilbert.SeededDirect
open Formula OpenB DirectRules

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def liftThree {a b c d : Formula} (base : Tree (imp a (imp b (imp c d)))) :
    (xs : List Nat) → Tree (imp (quantify xs a) (imp (quantify xs b)
      (imp (quantify xs c) (quantify xs d))))
  | [] => base
  | i::xs => by
    let Γ := [all i (quantify xs c),all i (quantify xs b),all i (quantify xs a)]
    have f : Seq Γ (all i (quantify xs a)) := Seq.top.weak.weak
    have g : Seq Γ (all i (quantify xs b)) := Seq.top.weak
    have h : Seq Γ (all i (quantify xs c)) := Seq.top
    have y := (((Seq.mp.liftTree (liftThree base xs)).mp f.spec).mp g.spec).mp h.spec
    exact (Seq.gen i y (by simp [Fresh,Γ,occurs])).intro.intro.intro.proof

private def guardedThree {a b c d : Formula} (u : Tree (imp a (imp b (imp c d)))) :
    Tree (imp (guards a) (imp (guards b) (imp (guards c) (guards d)))) := by
  let Γ := [guards c,guards b,guards a]
  have f : Seq Γ (guards a) := Seq.top.weak.weak
  have g : Seq Γ (guards b) := Seq.top.weak
  have t := ((Seq.mp.liftTree (applyUnderGuards u)).mp f).mp g
  have v := applyUnderGuards (Seq.self (Γ:=[]) (imp c d)).proof
  have r : Seq Γ (guards d) := ((Seq.mp.liftTree v).mp t).mp Seq.top
  exact r.intro.intro.intro.proof

def useTable := imp C2.matrix (imp SeededTable.atGamma C2.answer)
def useAll := guards (quantify PointSequence.vars useTable)
def available := guards (quantify PointSequence.vars SeededTable.clause)
def tasks := conj PointLimit.readings useAll
def remaining := universal (imp ChainTail.result (imp C2.facts tasks))

private def applyOne : Tree (imp SeededTable.clause
    (imp (imp C2.matrix CriticalColumns.unbounded)
      (imp useTable (imp C2.matrix C2.answer)))) := by
  let Γ := [C2.matrix,useTable,imp C2.matrix CriticalColumns.unbounded,SeededTable.clause]
  have a : Seq Γ SeededTable.clause := Seq.top.weak.weak.weak
  have b : Seq Γ (imp C2.matrix CriticalColumns.unbounded) := Seq.top.weak.weak
  have c : Seq Γ useTable := Seq.top.weak
  have d := (a.mp Seq.top).mp (b.mp Seq.top)
  exact ((c.mp Seq.top).mp d).intro.intro.intro.intro.proof

def applyAll : Tree (imp available (imp PointLimit.goal (imp useAll C2.needed))) :=
  guardedThree (liftThree applyOne PointSequence.vars)

private def atIndices : Seq context (quantify PointSequence.vars SeededTable.clause) := by
  have d := Seq.gen 51 SeededTable.collect (fr (by decide +kernel))
  have e := Seq.gen 27 d (fr (by decide +kernel))
  have f := Seq.gen 53 e (fr (by decide +kernel))
  have g := Seq.gen 36 f (fr (by decide +kernel))
  have h := Seq.gen 34 g (fr (by decide +kernel))
  exact Seq.gen 33 h (fr (by decide +kernel))

def collect : Seq context available := by
  let Γ := succAt 81 0 :: succAt 80 81 :: Statement.inductiveAtZero.change 0 80 :: context
  have r : Seq Γ (quantify PointSequence.vars SeededTable.clause) := atIndices.weak.weak.weak
  have y := Seq.gen 81 r.intro.intro.intro (fr (by decide +kernel))
  exact Seq.gen 80 y (fr (by decide +kernel))

def reduce : Tree (imp remaining C2.remaining) := by
  let Γ := ChainTail.result::context
  let p := imp C2.facts tasks
  have d : Seq Γ (imp p (imp C2.facts C2.needed)) := by
    have a : Seq (C2.facts::p::Γ) available := collect.weak.weak.weak
    have b : Seq (C2.facts::p::Γ) p := Seq.top.weak
    have t := b.mp Seq.top
    have r := PointLimit.collect.weak.weak.weak.mp t.first
    exact ((((Seq.mp.liftTree applyAll).mp a).mp r).mp t.second).intro.intro
  exact DirectRules.cut Γ 10 d

def finish (d : Checked remaining) : Checked Direct.segmentInput :=
  C2.finish (step (compile reduce) d)

def withTail (d : Checked remaining) (arith : Checked Direct.readout) :
    LTF.B.UpperInput := Direct.withTail (finish d) arith

#check reduce
#print axioms reduce
#check finish
#print axioms finish
#check withTail
#print axioms withTail
end LTF.C.Hilbert.SeededDirect
