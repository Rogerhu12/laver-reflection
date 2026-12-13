import LTF.UD1.IterFields

/-! A strengthened induction predicate compares with *all* histories
that are defined through the current index. This avoids silently
assuming that one can restrict an arbitrary witness to a shorter graph.
The arguments of 'iterate' are internal base and step derivations. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

def stepBody (k : Kind) : Formula :=
  match k with
  | .add => succAt 116 117
  | .mul => OpenB.read (B.ArithGraph.addition (116 : Fin 165) 140 117)
  | .pow => OpenB.read (B.ArithGraph.multiplication (116 : Fin 165) 140 117)

def advance (k : Kind) (a b : Nat) := ((stepBody k).change 116 a).change 117 b
def transition (k : Kind) := uniqueAt (advance k 139 142) (advance k 139 143)
def premise (k : Kind) := all 139 (imp (N 139) (transition k))

def start (k : Kind) (f : Nat) := ex 110 (ex 111
  (conj (vacuous 110) (conj (cell f 110 111) (initial k 111))))
def path (k : Kind) (f y : Nat) := all 110 (imp (mem 110 y)
  (all 111 (imp (succAt 110 111)
    (all 114 (imp (cell f 110 114)
      (all 115 (imp (cell f 111 115) (advance k 114 115))))))))
def record (k : Kind) (f y z : Nat) := conj (clean f y)
  (conj (single f y) (conj (start k f) (conj (path k f y) (cell f y z))))
def graph (k : Kind) (y z : Nat) := conj (N 140)
  (conj (N y) (ex 160 (record k 160 y z)))
def normalized (k : Kind) := all 140 (all 141
  (imp (conj (N 140) (N 141)) (uniqueAt (graph k 141 142) (graph k 141 143))))

def competitor (k : Kind) (y : Nat) := conj (conj (N 127) (le y 127))
  (conj (single 128 127) (conj (start k 128) (path k 128 127)))

def forced (k : Kind) (y z : Nat) := all 127 (all 128
  (imp (competitor k y) (all 143 (imp (cell 128 y 143) (eq z 143)))))
def answer (k : Kind) (y z : Nat) := conj (N z)
  (conj (ex 160 (record k 160 y z)) (forced k y z))
def test (k : Kind) (y : Nat) := ex 142 (answer k y 142)
def initialData (k : Kind) := conj (vacuous 4) (source k)
def nextData (k : Kind) := conj (succAt 4 5) (conj (N 4) (conj (test k 4) (premise k)))

def iterate (k : Kind) (a : Rule (initialData k) (test k 4))
    (b : Rule (nextData k) (test k 5)) :
    Rule (conj (N 140) (premise k)) (Induction.result (test k 0)) := by
  let Γ := [conj (N 140) (premise k)]
  have p : Seq Γ (conj (N 140) (premise k)) := Seq.top
  have h := (Seq.mp.liftTree (seed k)).mp p.first
  have z : Seq Γ (all 4 (imp (vacuous 4) (test k 4))) :=
    Seq.gen 4 (Seq.intro ((Seq.mp.liftTree a).mp (Seq.pair Seq.top h.weak)))
      (fresh (by cases k <;> decide))
  let Δ := [succAt 4 5,test k 4,N 4,conj (N 140) (premise k)]
  have u : Seq Δ (nextData k) := Seq.pair Seq.top
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak p.second.weak.weak.weak))
  have t : Seq Γ (all 4 (imp (N 4) (imp (test k 4)
      (all 5 (imp (succAt 4 5) (test k 5)))))) :=
    Seq.gen 4 (Seq.gen 5 ((Seq.mp.liftTree b).mp u).intro
      (fresh (by cases k <;> decide))).intro.intro (fresh (by cases k <;> decide))
  have c : Induction.Clear (test k 0) := by cases k <;> constructor <;> decide
  have j : Seq Γ (Induction.base (test k 0)) := by cases k <;> exact z
  have m : Seq Γ (Induction.onNaturals (test k 0)) := by cases k <;> exact t
  exact (((Seq.mp.liftTree (Induction.guardedProof _ c)).mp j).mp m).intro.proof

private def compare (k : Kind) : Rule (forced k 141 142)
    (imp (graph k 141 143) (eq 142 143)) := by
  let Γ := [graph k 141 143,forced k 141 142]
  have s : Seq Γ (forced k 141 142) := Seq.top.weak
  have g : Seq Γ (graph k 141 143) := Seq.top
  have f : Seq Γ (imp (conj (conj (N 141) (le 141 141)) (conj (single 160 141)
      (conj (start k 160) (path k 160 141))))
      (all 143 (imp (cell 160 141 143) (eq 142 143)))) := by
    cases k <;> exact (s.inst 141 (by decide)).inst 160 (by decide)
  have d : Seq Γ (eq 142 143) := by
    apply Seq.obtainEx g.second.second _ (fresh (by cases k <;> decide)) (by decide)
    have r : Seq (record k 160 141 143::Γ) (record k 160 141 143) := Seq.top
    have w := Seq.pair r.second.first (Seq.pair r.second.second.first r.second.second.second.first)
    exact (f.weak.mp (Seq.pair (Seq.pair g.second.first.weak (Seq.intro (Seq.ax (.refl 141)))) w)).spec.mp
      r.second.second.second.second
  exact d.intro.intro.proof

def conclude (k : Kind) (r : Rule (conj (N 140) (premise k)) (Induction.result (test k 0))) :
    Rule (all 140 (imp (N 140) (premise k))) (normalized k) := by
  let q := all 140 (imp (N 140) (premise k))
  let Γ := [conj (N 140) (N 141),q]
  have m : Seq Γ (conj (N 140) (N 141)) := Seq.top
  have l : Seq Γ q := Seq.top.weak
  have p := (Seq.mp.liftTree r).mp (Seq.pair m.first (l.spec.mp m.first))
  have a : Seq Γ (imp (N 141) (test k 141)) := by cases k <;> exact p.inst 141 (by decide)
  have z : Seq Γ (uniqueAt (graph k 141 142) (graph k 141 143)) := by
    apply Seq.obtainEx (a.mp m.second) _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let Δ := answer k 141 142::Γ
    have t : Seq Δ (answer k 141 142) := Seq.top
    have v : Seq Δ (graph k 141 142) := Seq.pair m.first.weak (Seq.pair m.second.weak t.second.first)
    have e := (Seq.mp.liftTree (compare k)).mp t.second.second
    exact Seq.witness 142 (Seq.pair t.first (Seq.pair v
      (Seq.gen 143 e (fresh (by cases k <;> decide)))))
  exact (Seq.gen 140 (Seq.gen 141 z.intro (fresh (by cases k <;> decide)))
    (fresh (by cases k <;> decide))).intro.proof

def recursion (k : Kind) (a : Rule (initialData k) (test k 4))
    (b : Rule (nextData k) (test k 5)) :
    Rule (all 140 (imp (N 140) (premise k))) (normalized k) :=
  conclude k (iterate k a b)

def addPremise : Tree (all 140 (imp (N 140) (premise .add))) := by
  have s : Tree (premise .add) := Tree.generalize 139 successorValue
  exact Tree.generalize 140 (Tree.mp (.leaf (.const _ _)) s)

#print axioms recursion
end LTF.UD1.Iteration
