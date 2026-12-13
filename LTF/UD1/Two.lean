import LTF.U1.Readout

/-! The exact numeral graph in the fixed translated powers. -/
namespace LTF.UD1.Powers
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def node (i : Nat) (p q : Formula) := neg (all i (imp p (neg q)))

private def unpack (i : Nat) (p q : Formula) : Rule (node i p q) (ex i (conj p q)) := by
  let Γ := [all i (neg (conj p q)),node i p q]
  have h : Seq Γ (all i (neg (conj p q))) := Seq.top
  have d : Seq Γ (imp p (neg q)) := Seq.dne h.spec
  exact (Seq.deny (Seq.gen i d (by simp [Fresh,Γ,node,occurs])) Seq.top.weak).intro.proof

private def unit (i : Fin 160) := OpenB.read (B.ArithGraph.numeral 1 i)
def two (i : Fin 160) := OpenB.read (B.ArithGraph.numeral 2 i)

private def units : Rule (unit 8) (imp (unit 4) (eq 8 4)) := by
  let Γ := [unit 4,unit 8]
  have u : Seq Γ (node 6 (vacuous 6) (succAt 6 8)) :=
    Alpha.convert (Seq.top.weak : Seq Γ (unit 8)) (by decide)
  have v : Seq Γ (node 9 (vacuous 9) (succAt 9 4)) :=
    Alpha.convert (Seq.top : Seq Γ (unit 4)) (by decide)
  have x := (Seq.mp.liftTree (unpack 6 _ _)).mp u
  have y := (Seq.mp.liftTree (unpack 9 _ _)).mp v
  have d : Seq Γ (eq 8 4) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    let Δ := conj (vacuous 9) (succAt 9 4)::conj (vacuous 6) (succAt 6 8)::Γ
    have a : Seq Δ (conj (vacuous 6) (succAt 6 8)) := Seq.top.weak
    have b : Seq Δ (conj (vacuous 9) (succAt 9 4)) := Seq.top
    have f : Seq Δ (imp (vacuous 6) (imp (vacuous 9) (eq 6 9))) :=
      ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst 6
        (by decide)).inst 9 (by decide)
    have s : Seq Δ (succAt 9 8) := eqMove ((f.mp a.first).mp b.first) a.second (by decide)
    have t : Seq Δ (imp (succAt 9 8) (imp (succAt 9 4) (eq 8 4))) :=
      ((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 5 succUnique))).inst 9
        (by decide)).inst 4 (by decide)
    exact (t.mp s).mp b.second
  exact d.intro.intro.proof

def twoSame : Rule (two 158) (imp (two 140) (eq 158 140)) := by
  let Γ := [two 140,two 158]
  have a : Seq Γ (node 8 (unit 8) (succAt 8 158)) :=
    (Seq.mp.liftTree (Alpha.sound 24 (two 158) (node 8 (unit 8) (succAt 8 158))
      (by decide))).mp Seq.top.weak
  have b : Seq Γ (node 4 (unit 4) (succAt 4 140)) :=
    (Seq.mp.liftTree (Alpha.sound 32 (two 140) (node 4 (unit 4) (succAt 4 140))
      (by decide))).mp Seq.top
  have x := (Seq.mp.liftTree (unpack 8 _ _)).mp a
  have y := (Seq.mp.liftTree (unpack 4 _ _)).mp b
  have d : Seq Γ (eq 158 140) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    let Δ := conj (unit 4) (succAt 4 140)::conj (unit 8) (succAt 8 158)::Γ
    have r : Seq Δ (conj (unit 8) (succAt 8 158)) := Seq.top.weak
    have s : Seq Δ (conj (unit 4) (succAt 4 140)) := Seq.top
    have e := ((Seq.mp.liftTree units).mp r.first).mp s.first
    have w : Seq Δ (succAt 4 158) := eqMove e r.second (by decide)
    have t : Seq Δ (imp (succAt 4 158) (imp (succAt 4 140) (eq 158 140))) :=
      ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 5 succUnique))).inst 158
        (by decide)).inst 140 (by decide)
    exact (t.mp w).mp s.second
  exact d.intro.intro.proof

end LTF.UD1.Powers
