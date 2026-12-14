import LTF.U1.Readout

/-! Addition by the numeral 1 in the actual B graph. The start and end
entries use different temporary names from the two queries of the step.
Only the converse needs the existence part of the addition law. -/
namespace LTF.UD1.AddOne
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def add (a b : Fin 160) := OpenB.read (B.ArithGraph.addition a 124 b)
private def nAt (i : Nat) := inductiveAtZero.change 0 i

def oneExists : Tree (ex 124 one) := by
  have z : Seq [] (ex 0 (vacuous 0)) := Seq.ax .empty
  have r : Seq [] (ex 124 one) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    have n : Seq [vacuous 0] (imp (vacuous 0) (nAt 0)) :=
      (Seq.mp.liftTree Induction.natBase).inst 0 (by decide +kernel)
    have e := (Seq.mp.liftTree Orbit.successorExists).mp (n.mp (Seq.top : Seq [vacuous 0] (vacuous 0)))
    have s : Seq [vacuous 0] (ex 124 (succAt 0 124)) := Alpha.convert e (by decide +kernel)
    apply Seq.obtainEx s _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := all 0 (imp (vacuous 0) (neg (succAt 0 124)))
    have u : Seq [p,succAt 0 124,vacuous 0] p := Seq.top
    exact Seq.witness 124 (Seq.deny Seq.top.weak (u.spec.mp Seq.top.weak.weak))
  exact r.proof

private def promoted : Rule one (imp (vacuous 161) (succAt 161 124)) := by
  let Γ := [neg (succAt 161 124),vacuous 161,one]
  have n : Seq Γ (neg (succAt 161 124)) := Seq.top
  have z : Seq Γ (vacuous 161) := Seq.top.weak
  have f : Seq Γ (imp (vacuous 161) (imp (vacuous 0) (eq 161 0))) :=
    ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst 161
      (by decide +kernel)).inst 0 (by decide +kernel)
  have r : Seq (vacuous 0::Γ) (neg (succAt 0 124)) :=
    eqMove ((f.mp z).weak.mp Seq.top) n.weak (by decide +kernel)
  have a := Seq.gen 0 r.intro (fresh (by decide +kernel))
  exact (Seq.raa a Seq.top.weak.weak).intro.intro.proof

def another := OpenB.read (B.ArithGraph.numeral 1 (125 : Fin 160))

def oneUnique : Tree (all 124 (all 125 (imp one (imp another (eq 124 125))))) := by
  let Γ := [another,one]
  have n : Seq Γ (ex 161 (vacuous 161)) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  have h : Seq Γ one := Seq.top.weak
  have t : Seq Γ (imp another (imp (vacuous 161) (succAt 161 125))) :=
    (Seq.mp.liftTree (Tree.generalize 124 promoted)).inst 125 (by decide +kernel)
  have a := (Seq.mp.liftTree promoted).mp h
  have b := t.mp (Seq.top : Seq Γ another)
  have f : Seq Γ (imp (succAt 161 124) (imp (succAt 161 125) (eq 124 125))) :=
    (((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5
      succUnique)))).inst 161 (by decide +kernel)).inst 124 (by decide +kernel)).inst 125 (by decide +kernel)
  have d : Seq Γ (eq 124 125) := by
    apply Seq.obtainEx n _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (f.weak.mp (a.weak.mp Seq.top)).mp (b.weak.mp Seq.top)
  exact Tree.generalize 124 (Tree.generalize 125 d.intro.intro.proof)

def natural : Rule one (nat 124) := by
  let Γ := [neg (nAt 124),one]
  have u : Seq Γ (imp (vacuous 0) (nAt 0)) :=
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide +kernel)
  have t : Seq Γ (imp (nAt 0) (all 5 (imp (succAt 0 5) (nAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide +kernel)
  have v : Seq (vacuous 0::Γ) (imp (succAt 0 124) (nAt 124)) :=
    (t.weak.mp (u.weak.mp Seq.top)).inst 124 (by decide +kernel)
  have r : Seq (vacuous 0::Γ) (neg (succAt 0 124)) :=
    Seq.deny (v.weak.mp Seq.top) Seq.top.weak.weak
  have a := Seq.gen 0 r.intro (fresh (by decide +kernel))
  have m : Seq [one] (nAt 124) := Seq.raa a Seq.top.weak
  have n : Seq [one] (nat 124) := Alpha.convert m (by decide +kernel)
  exact n.intro.proof

private def startEntry := OpenB.read (B.ArithGraph.entry (160 : Fin 163) 161 162)
private def endEntry := OpenB.read (B.ArithGraph.entry (160 : Fin 161) 124 142)
private def firstQuery (x : Fin 164) := OpenB.read (B.ArithGraph.entry (160 : Fin 164) 161 x)
private def lastQuery (y : Fin 165) := OpenB.read (B.ArithGraph.entry (160 : Fin 165) 124 y)

private def firstChange : Rule startEntry (firstQuery 162) :=
  Alpha.sound 96 _ _ (by decide +kernel)

private def lastChange : Rule endEntry (lastQuery 142) :=
  Alpha.sound 96 _ _ (by decide +kernel)

private def seed := conj (vacuous 161) (conj startEntry (eq 140 162))
private def transitions := OpenB.read (B.ArithGraph.steps
  (fun _ a b => B.ArithGraph.successor a b) (140 : Fin 161) 124 160)
private def history := conj (OpenB.read (B.ArithGraph.pairsOnly (160 : Fin 161) 124))
  (conj (OpenB.read (B.ArithGraph.totalSingle (160 : Fin 161) 124))
    (conj (ex 161 (ex 162 seed)) (conj transitions endEntry)))
private def ctx := [seed,ex 162 seed,history,add 140 142,one]

private def readStep : Seq ctx (succAt 140 142) := by
  have h : Seq ctx history := Seq.top.weak.weak
  have s : Seq ctx seed := Seq.top
  have o : Seq ctx one := Seq.top.weak.weak.weak.weak
  have k := ((Seq.mp.liftTree promoted).mp o).mp s.first
  have p : Seq ctx (iff (mem 161 124) (le 161 161)) := k.inst 161 (by decide +kernel)
  have m := p.second.mp (Seq.intro (Seq.ax (.refl 161)))
  have t := h.second.second.second
  have a : Seq ctx (imp (succAt 161 124) (all 163 (imp (firstQuery 163)
      (all 164 (imp (lastQuery 164) (succAt 163 164)))))) :=
    (t.first.spec.mp m).inst 124 (by decide +kernel)
  have b : Seq ctx (imp (firstQuery 162)
      (all 164 (imp (lastQuery 164) (succAt 162 164)))) :=
    (a.mp k).inst 162 (by decide +kernel)
  have v : Seq ctx (imp (lastQuery 142) (succAt 162 142)) :=
    (b.mp ((Seq.mp.liftTree firstChange).mp s.second.first)).inst 142 (by decide +kernel)
  have d := v.mp ((Seq.mp.liftTree lastChange).mp t.second)
  have n : Seq (neg (succAt 140 142)::ctx) (neg (succAt 140 142)) := Seq.top
  exact Seq.raa d.weak (eqMove s.second.second.weak n (by decide +kernel))

def forward : Rule one (imp (add 140 142) (succAt 140 142)) := by
  have h : Seq [add 140 142,one] (add 140 142) := Seq.top
  have p : Seq [add 140 142,one] (ex 160 history) := h.second.second
  have d : Seq [add 140 142,one] (succAt 140 142) := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq [history,add 140 142,one] history := Seq.top
    apply Seq.obtainEx t.second.second.first _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx Seq.top readStep (fresh (by decide +kernel)) (by decide +kernel)
  exact d.intro.intro.proof


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def output := conj (nat 142) (conj (add 140 142)
  (all 143 (imp (add 140 143) (eq 142 143))))
private def given := [one,nat 140,addLaw]

private def backward : Seq given (imp (succAt 140 145) (add 140 145)) := by
  have h : Seq given addLaw := Seq.top.weak.weak
  have o : Seq given one := Seq.top
  have t : Seq given (imp (conj (nat 140) (nat 124)) (ex 142 output)) :=
    exactAt (h.spec.inst 124 (by decide +kernel)) (by decide +kernel)
  have x := t.mp (Seq.pair (Seq.top.weak : Seq given (nat 140)) ((Seq.mp.liftTree natural).mp o))
  have f : Seq given (imp (succAt 140 142) (imp (succAt 140 145) (eq 142 145))) :=
    (((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5
      succUnique)))).inst 140 (by decide +kernel)).inst 142 (by decide +kernel)).inst 145 (by decide +kernel)
  apply Seq.obtainEx x _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.intro
  let Γ := succAt 140 145::output::given
  have a : Seq Γ output := Seq.top.weak
  have r := ((Seq.mp.liftTree forward).mp o.weak.weak).mp a.second.first
  exact exactAt (eqMove ((f.weak.weak.mp r).mp Seq.top) a.second.first (by decide +kernel)) (by decide +kernel)

def comparison : Rule addLaw (all 140 (all 145 (imp (nat 140)
    (imp one (iff (add 140 145) (succAt 140 145)))))) := by
  have t : Seq given (imp one (imp (add 140 145) (succAt 140 145))) :=
    (Seq.mp.liftTree (Tree.generalize 142 forward)).inst 145 (by decide +kernel)
  have r := Seq.pair (t.mp (Seq.top : Seq given one)) backward
  have v := Seq.gen 145 r.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 140 v (fresh (by decide +kernel))).intro.proof

def atSize : Rule addLaw
    (imp (nat 70) (imp one (iff (add 70 134) (succAt 70 134)))) := by
  have h : Seq [addLaw] (all 140 (all 145 (imp (nat 140)
      (imp one (iff (add 140 145) (succAt 140 145)))))) := ⟨comparison⟩
  have t : Seq [addLaw] (imp (nat 70) (imp one (iff (add 70 134) (succAt 70 134)))) :=
    exactAt ((h.inst 70 (by decide +kernel)).inst 134 (by decide +kernel)) (by decide +kernel)
  exact t.intro.proof

def atRow : Rule addLaw
    (imp (nat 120) (imp one (iff (add 120 126) (succAt 120 126)))) := by
  have h : Seq [addLaw] (all 140 (all 145 (imp (nat 140)
      (imp one (iff (add 140 145) (succAt 140 145)))))) := ⟨comparison⟩
  have t : Seq [addLaw] (imp (nat 120) (imp one (iff (add 120 126) (succAt 120 126)))) :=
    exactAt ((h.inst 120 (by decide +kernel)).inst 126 (by decide +kernel)) (by decide +kernel)
  exact t.intro.proof

#print axioms atSize
#print axioms atRow
end LTF.UD1.AddOne
