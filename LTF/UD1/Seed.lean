import LTF.U1.Readout

/-! The initial value and the successor step of the three histories.
The input 140 is kept fixed. In the multiplication and power cases
the step uses the previous graph with its operands in accumulator-first
order. The output and comparison slots are always 142 and 143. -/
namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

inductive Kind where
  | add
  | mul
  | pow

def N (i : Nat) := Statement.inductiveAtZero.change 0 i

def uniqueAt (p q : Formula) := ex 142 (conj (N 142)
  (conj p (all 143 (imp q (eq 142 143)))))

def unitAt (i : Nat) := neg (all 0 (imp (vacuous 0) (neg (succAt 0 i))))

def initial (k : Kind) (i : Nat) : Formula :=
  match k with
  | .add => eq 140 i
  | .mul => vacuous i
  | .pow => unitAt i

def source (k : Kind) := uniqueAt (initial k 142) (initial k 143)

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q : Formula} {i j : Nat}

/-- Introduce a witness at an already occupied slot. -/
def give (j : Nat) (h : Seq Γ p) (ok : q.allowed i j = true)
    (e : q.change i j = p) : Seq Γ (ex i q) := by
  have r : Seq (all i (neg q)::Γ) (all i (neg q)) := Seq.top
  have n : Seq (all i (neg q)::Γ) (neg (q.change i j)) := r.inst j ok
  rw [e] at n
  exact Seq.deny h.weak n

def empties : Tree (all 8 (all 4 (imp (vacuous 8) (imp (vacuous 4) (eq 8 4))))) :=
  Tree.generalize 8 (Tree.generalize 4 emptyUnique)

def successors : Tree (all 4 (all 8 (all 5 (imp (succAt 4 8)
    (imp (succAt 4 5) (eq 8 5)))))) :=
  Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique))

def emptyNat : Tree (all 4 (imp (vacuous 4) (N 4))) := Induction.natBase

def succNat : Tree (all 4 (imp (N 4) (all 5 (imp (succAt 4 5) (N 5))))) :=
  Induction.natStep

def supply : Tree (all 0 (imp Statement.inductiveAtZero (ex 5 (succAt 0 5)))) :=
  Tree.generalize 0 Orbit.successorExists

def vacant : Tree (ex 4 (vacuous 4)) := by
  have d : Seq [] (ex 4 (vacuous 4)) :=
    Alpha.convert (Seq.ax .empty) (by decide)
  exact d.proof

private def identityValue : Rule (N 140) (source .add) := by
  have z : Seq [N 140] (N 140) := Seq.top
  have d : Seq [N 140] (source .add) := by
    apply give 140 (Seq.pair z (Seq.pair (Seq.ax (.refl 140))
      (Seq.gen 143 (Seq.self (eq 140 143)) (fresh (by decide))))) (by decide)
    rfl
  exact d.intro.proof

private def emptyValue : Tree (source .mul) := by
  let Δ := [vacuous 4]
  have z : Seq Δ (vacuous 4) := Seq.top
  have e : Seq Δ (imp (vacuous 4) (imp (vacuous 143) (eq 4 143))) := by
    have a : Seq Δ (all 4 (imp (vacuous 8) (imp (vacuous 4) (eq 8 4)))) :=
      (Seq.mp.liftTree empties).spec
    have b : Seq Δ (imp (vacuous 8) (imp (vacuous 143) (eq 8 143))) :=
      a.inst 143 (by decide)
    exact (Seq.gen 8 b (fresh (by decide))).inst 4 (by decide)
  have d : Seq Δ (source .mul) :=
    give 4 (Seq.pair ((Seq.mp.liftTree emptyNat).spec.mp z)
      (Seq.pair z (Seq.gen 143 (e.mp z) (fresh (by decide))))) (by decide) rfl
  exact (Seq.obtainEx (Seq.mp.liftTree vacant) d (fresh (by decide)) (by decide)).proof

private def oneUnique : Rule (vacuous 4) (imp (succAt 4 5)
    (all 143 (imp (unitAt 143) (eq 5 143)))) := by
  let Δ := [succAt 4 5,vacuous 4]
  have z : Seq Δ (vacuous 4) := Seq.top.weak
  have s : Seq Δ (succAt 4 5) := Seq.top
  have e : Seq Δ (imp (vacuous 0) (imp (vacuous 4) (eq 0 4))) :=
    ((Seq.mp.liftTree empties).inst 0 (by decide)).spec
  have u : Seq Δ (imp (succAt 4 5) (imp (succAt 4 143) (eq 5 143))) := by
    have a : Seq Δ (imp (succAt 4 8) (imp (succAt 4 143) (eq 8 143))) :=
      (Seq.mp.liftTree successors).spec.spec.inst 143 (by decide)
    exact (Seq.gen 8 a (fresh (by decide))).inst 5 (by decide)
  have d : Seq Δ (all 143 (imp (unitAt 143) (eq 5 143))) := by
    apply Seq.gen 143 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.raa _ (Seq.top.weak (q := neg (eq 5 143)))
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.deny _ Seq.top.weak.weak
    let Θ := succAt 0 143::vacuous 0::neg (eq 5 143)::unitAt 143::Δ
    have h : Seq Θ (eq 0 4) := (e.weak.weak.weak.weak.mp Seq.top.weak).mp z.weak.weak.weak.weak
    have t : Seq Θ (succAt 4 143) := eqMove h Seq.top (by decide)
    exact ((u.mp s).weak.weak.weak.weak).mp t
  exact d.intro.intro.proof

private def unitValue : Tree (source .pow) := by
  have z : Seq [vacuous 4] (vacuous 4) := Seq.top
  have n := (Seq.mp.liftTree emptyNat).spec.mp z
  have p : Seq [vacuous 4] (imp (N 4) (ex 5 (succAt 4 5))) :=
    (Seq.mp.liftTree supply).inst 4 (by decide)
  let Δ := [succAt 4 5,vacuous 4]
  have s : Seq Δ (succAt 4 5) := Seq.top
  have t : Seq Δ (unitAt 5) := by
    let c := all 0 (imp (vacuous 0) (neg (succAt 0 5)))
    have h : Seq (c::Δ) c := Seq.top
    exact Seq.deny s.weak ((h.inst 4 (by decide)).mp z.weak.weak)
  have a := ((Seq.mp.liftTree succNat).spec.mp n).spec.weak.mp s
  have b := ((Seq.mp.liftTree oneUnique).mp z).weak.mp s
  have d : Seq Δ (source .pow) :=
    give 5 (Seq.pair a (Seq.pair t b)) (by decide) rfl
  have k := Seq.obtainEx (p.mp n) d (fresh (by decide)) (by decide)
  exact (Seq.obtainEx (Seq.mp.liftTree vacant) k (fresh (by decide)) (by decide)).proof

def seed (k : Kind) : Rule (N 140) (source k) :=
  match k with
  | .add => identityValue
  | .mul => Tree.mp (.leaf (.const _ _)) emptyValue
  | .pow => Tree.mp (.leaf (.const _ _)) unitValue

def follows (i : Nat) := succAt 139 i

def successorValue : Rule (N 139) (uniqueAt (follows 142) (follows 143)) := by
  have n : Seq [N 139] (N 139) := Seq.top
  have p : Seq [N 139] (imp (N 139) (ex 5 (succAt 139 5))) :=
    (Seq.mp.liftTree supply).inst 139 (by decide)
  let Δ := [succAt 139 5,N 139]
  have s : Seq Δ (succAt 139 5) := Seq.top
  have g : Seq Δ (imp (N 139) (all 5 (imp (succAt 139 5) (N 5)))) :=
    (Seq.mp.liftTree succNat).inst 139 (by decide)
  have a : Seq Δ (imp (succAt 139 8) (imp (succAt 139 143) (eq 8 143))) :=
    ((Seq.mp.liftTree successors).inst 139 (by decide)).spec.inst 143 (by decide)
  have e : Seq Δ (imp (succAt 139 5) (imp (succAt 139 143) (eq 5 143))) :=
    (Seq.gen 8 a (fresh (by decide))).inst 5 (by decide)
  have d : Seq Δ (uniqueAt (follows 142) (follows 143)) :=
    give 5 (Seq.pair ((g.mp n.weak).spec.mp s)
      (Seq.pair s (Seq.gen 143 (e.mp s) (fresh (by decide))))) (by decide) rfl
  exact (Seq.obtainEx (p.mp n) d (fresh (by decide)) (by decide)).intro.proof

#print axioms seed
#print axioms successorValue
end LTF.UD1.Iteration
