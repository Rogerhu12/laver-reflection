import LTF.UD1.Inst
import LTF.UD1.PackingPrefix
import LTF.UD1.Bounds

/-! D08. Supply the actual index b+d*a and the length d*d. -/
namespace LTF.UD1.Address
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic LTF.UD1.PackingPrefix
open OpenB (read)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def downward (j : Nat) := all 120 (imp (mem 120 j) (inductiveAtZero.change 0 120))

def memberNat : Tree (Induction.result (downward 0)) := LTF.UD1.membersNatural

def arguments : Rule (conj (nat 70) rowCol) (conj (nat 120) (nat 121)) := by
  let H := conj (nat 70) rowCol
  have h : Seq [H] H := Seq.top
  have b : Seq [H] (imp (inductiveAtZero.change 0 70) (downward 70)) :=
    (Seq.mp.liftTree memberNat).inst 70 (by decide)
  have v := b.mp (Alpha.convert h.first (by decide))
  have c : Seq [H] (imp (mem 121 70) (inductiveAtZero.change 0 121)) :=
    v.inst 121 (by decide)
  have x : Seq [H] (nat 120) := Alpha.convert (v.spec.mp h.second.first) (by decide)
  have y : Seq [H] (nat 121) := Alpha.convert (c.mp h.second.second) (by decide)
  exact (Seq.pair x y).intro.proof

def graphTotal (f : B.ArithGraph.Ternary) := all 140 (all 141
  (imp (conj (nat 140) (nat 141))
    (ex 142 (conj (nat 142) (read (f (140 : Fin 160) 141 142))))))

def existence (f : B.ArithGraph.Ternary) : Rule (graphLaw f) (graphTotal f) := by
  let a := read (f (140 : Fin 160) 141 142)
  let u := all 143 (imp (read (f (140 : Fin 160) 141 143)) (eq 142 143))
  let H := conj (nat 142) (conj a u)
  have h : Seq [H] H := Seq.top
  exact underAll 140 (underAll 141 (underImp (conj (nat 140) (nat 141))
    (Stage.liftEx 142 (Seq.pair h.first h.second.first).intro.proof)))

private def side := conj (nat 70) mulLaw
private def area := conj (nat 135) square
def size : Rule side (ex 135 area) := by
  have h : Seq [side] side := Seq.top
  have g := (Seq.mp.liftTree (existence B.ArithGraph.multiplication)).mp h.second
  let w := conj (nat 142) (read (B.ArithGraph.multiplication (70 : Fin 160) 70 142))
  have u : Seq [side] (imp (conj (nat 70) (nat 70)) (ex 142 w)) :=
    Inst.atPair g 70 70 (by decide) (by decide) (by decide) (by decide +kernel)
  have d : Seq [side] (ex 135 area) := by
    apply Seq.obtainEx (u.mp (Seq.pair h.first h.first)) _ (fresh (by decide)) (by decide)
    have t : Seq [w,side] w := Seq.top
    apply Seq.deny t.weak
    have n : Seq [all 135 (neg area),w,side] (all 135 (neg area)) := Seq.top
    exact Inst.atName n 142 (by decide) (by decide +kernel)
  exact d.intro.proof

private def offset := conj (nat 127) (read (B.ArithGraph.multiplication (70 : Fin 160) 120 127))
private def position := read (B.ArithGraph.addition (121 : Fin 160) 127 128)

private def multiply : Rule (conj side (nat 120)) (ex 127 offset) := by
  let H := conj side (nat 120)
  have h : Seq [H] H := Seq.top
  have g := (Seq.mp.liftTree (existence B.ArithGraph.multiplication)).mp h.first.second
  let w := conj (nat 142) (read (B.ArithGraph.multiplication (70 : Fin 160) 120 142))
  have u : Seq [H] (imp (conj (nat 70) (nat 120)) (ex 142 w)) :=
    Inst.atPair g 70 120 (by decide) (by decide) (by decide) (by decide +kernel)
  have d : Seq [H] (ex 127 offset) := by
    apply Seq.obtainEx (u.mp (Seq.pair h.first.first h.second)) _ (fresh (by decide)) (by decide)
    have t : Seq [w,H] w := Seq.top
    apply Seq.deny t.weak
    have n : Seq [all 127 (neg offset),w,H] (all 127 (neg offset)) := Seq.top
    exact Inst.atName n 142 (by decide) (by decide +kernel)
  exact d.intro.proof

private def add : Rule (conj addLaw (conj (nat 121) (nat 127))) (ex 128 position) := by
  let H := conj addLaw (conj (nat 121) (nat 127))
  have h : Seq [H] H := Seq.top
  have g := (Seq.mp.liftTree (existence B.ArithGraph.addition)).mp h.first
  let w := conj (nat 142) (read (B.ArithGraph.addition (121 : Fin 160) 127 142))
  have u : Seq [H] (imp (conj (nat 121) (nat 127)) (ex 142 w)) :=
    Inst.atPair g 121 127 (by decide) (by decide) (by decide) (by decide +kernel)
  have d : Seq [H] (ex 128 position) := by
    apply Seq.obtainEx (u.mp h.second) _ (fresh (by decide)) (by decide)
    have t : Seq [w,H] w := Seq.top
    apply Seq.deny t.second.weak
    have n : Seq [all 128 (neg position),w,H] (all 128 (neg position)) := Seq.top
    exact Inst.atName n 142 (by decide) (by decide +kernel)
  exact d.intro.proof

def addresses := all 120 (all 121 (imp rowCol (ex 128 address)))

def index : Rule (conj side addLaw) addresses := by
  let H := conj side addLaw
  have h : Seq [rowCol,H] H := Seq.top.weak
  have b := (Seq.mp.liftTree arguments).mp (Seq.pair h.first.first Seq.top)
  have m := (Seq.mp.liftTree multiply).mp (Seq.pair h.first b.first)
  have d : Seq [rowCol,H] (ex 128 address) := by
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    have v : Seq [offset,rowCol,H] offset := Seq.top
    have a := (Seq.mp.liftTree add).mp (Seq.pair h.second.weak (Seq.pair b.second.weak v.first))
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    exact Seq.witness 128 (Seq.witness 127 (Seq.pair v.second.weak Seq.top))
  exact (Seq.gen 120 (Seq.gen 121 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

/-- Every address in a square is strictly below its area. -/
def areaBound := all 135 (imp square (cellsAt (mem 128 135)))

private def allRows : Rule (conj addresses (cellsAt (mem 128 135))) extent := by
  let H := conj addresses (cellsAt (mem 128 135))
  have h : Seq [rowCol,H] H := Seq.top.weak
  have r : Seq [rowCol,H] rowCol := Seq.top
  have p := (h.second.spec.spec.mp r).spec
  have d : Seq [rowCol,H] (ex 128 (conj address (mem 128 135))) := by
    apply Seq.obtainEx (h.first.spec.spec.mp r) _ (fresh (by decide)) (by decide)
    exact Seq.witness 128 (Seq.pair Seq.top (p.weak.mp Seq.top))
  exact (Seq.gen 120 (Seq.gen 121 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def complete : Rule (conj (conj side addLaw) areaBound) frame := by
  let H := conj (conj side addLaw) areaBound
  have h : Seq [H] H := Seq.top
  have a := (Seq.mp.liftTree index).mp h.first
  have d : Seq [H] frame := by
    apply Seq.obtainEx ((Seq.mp.liftTree size).mp h.first.first) _ (fresh (by decide)) (by decide)
    have v : Seq [area,H] area := Seq.top
    have r := (Seq.mp.liftTree allRows).mp (Seq.pair a.weak (h.second.spec.weak.mp v.second))
    have n : Seq [area,H] (inductiveAtZero.change 0 135) := Alpha.convert v.first (by decide)
    exact Seq.witness 135 (Seq.pair n (Seq.pair v.second r))
  exact d.intro.proof

def frameOf (b : Rule arithmetic areaBound) : Rule arithmetic frame := by
  have h : Seq [arithmetic] arithmetic := Seq.top
  have n : Seq [arithmetic] (nat 70) := h.first.first.first.first.first.second.first.first
  have s := Seq.pair (Seq.pair n h.second.second.first) h.second.first
  exact ((Seq.mp.liftTree complete).mp (Seq.pair s ((Seq.mp.liftTree b).mp h))).intro.proof

#print axioms memberNat
#print axioms arguments
#print axioms size
#print axioms index
#print axioms frameOf

end LTF.UD1.Address
