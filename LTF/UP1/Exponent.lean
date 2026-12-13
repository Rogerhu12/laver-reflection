import LTF.U1.Orbit

/-!
# P08. The classified identity has positive exponent

The arithmetic graph below is the graph in the translated power test.
At exponent zero its two entries, from the starting clause and the
output clause, have the same argument. Single-valuedness forces the
output numeral to be one. On the orbit side the origin and the nonunit
generator exclude exactly that numeral.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open Descent (I edge)
open Stage (g)
open OpenB (read)

namespace PositiveLevel

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def isOne (x : Nat) := neg (all 0 (imp (vacuous 0) (neg (succAt 0 x))))

private def cell (x y : Fin 164) :=
  read (B.ArithGraph.entry (160 : Fin 164) x y)
private def output := read (B.ArithGraph.entry (160 : Fin 161) 1 70)
private def single := read (B.ArithGraph.totalSingle (160 : Fin 161) 1)
private def startValue := conj (vacuous 161)
  (conj (read (B.ArithGraph.entry (160 : Fin 163) 161 162)) (isOne 162))
private def start := ex 161 (ex 162 startValue)
private def unique := all 163 (imp (cell 1 163) (eq 163 70))

/-- Specialize totality at the last input and replace its chosen output
by the last graph entry. The different pair binders are compared in ZF. -/
private def lastUnique : Rule (conj single output) unique := by
  let p := conj single output
  let a := conj (read (B.ArithGraph.entry (160 : Fin 163) 1 162))
    (all 163 (imp (cell 1 163) (eq 163 162)))
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (le 1 1) (ex 162 a)) := h.first.inst 1 (by decide)
  have z : Seq [p] (cell 1 70) := Alpha.convert h.second (by decide)
  have u : Seq [a,p] a := Seq.top
  have r : Seq [a,p] (imp (cell 1 70) (eq 70 162)) := u.second.inst 70 (by decide)
  have w : Seq [a,p] unique := eqMove (reverse (r.mp z.weak)) u.second (by decide)
  have e := t.mp (Seq.intro (Seq.ax (.refl 1)))
  exact (Seq.obtainEx e w (fresh (by decide)) (by decide)).intro.proof

private def agree : Rule (conj (vacuous 1) unique) (imp start (isOne 70)) := by
  let p := conj (vacuous 1) unique
  have r : Seq [start,p] (isOne 70) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [startValue,ex 162 startValue,start,p]
    have h : Seq Γ p := Seq.top.weak.weak.weak
    have a : Seq Γ startValue := Seq.top
    let t := Tree.generalize 8 (Tree.generalize 4 emptyUnique)
    have u : Seq Γ (imp (vacuous 161) (imp (vacuous 1) (eq 161 1))) :=
      ((Seq.mp.liftTree t).inst 161 (by decide)).inst 1 (by decide)
    have b : Seq Γ (cell 161 162) := Alpha.convert a.second.first (by decide)
    have c : Seq Γ (cell 1 162) := eqMove ((u.mp a.first).mp h.first) b (by decide)
    have d : Seq Γ (imp (cell 1 162) (eq 162 70)) := h.second.inst 162 (by decide)
    exact eqMove (d.mp c) a.second.second (by decide)
  exact r.intro.intro.proof

private def graph := read (B.ArithGraph.exponentiation (158 : Fin 160) 1 70)
private def binary := conj (read (B.ArithGraph.numeral 2 (158 : Fin 160))) graph

private def matrix := conj (read (B.ArithGraph.pairsOnly (160 : Fin 161) 1))
  (conj single (conj start (conj
    (read (B.ArithGraph.steps (fun w a b => B.ArithGraph.multiplication a w b)
      (158 : Fin 161) 1 160)) output)))

private def evaluate : Rule (conj (vacuous 1) graph) (isOne 70) := by
  let p := conj (vacuous 1) graph
  have h : Seq [p] p := Seq.top
  have r : Seq [p] (isOne 70) := by
    have m : Seq [p] (ex 160 matrix) := h.second.second.second
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    have a : Seq [matrix,p] matrix := Seq.top
    have u := (Seq.mp.liftTree lastUnique).mp
      (Seq.pair a.second.first a.second.second.second.second)
    exact ((Seq.mp.liftTree agree).mp (Seq.pair h.first.weak u)).mp
      a.second.second.first
  exact r.intro.proof

def zeroPower : Rule (conj (vacuous 1) (pow2 1 70)) (isOne 70) := by
  let p := conj (vacuous 1) (pow2 1 70)
  have h : Seq [p] p := Seq.top
  have b : Seq [binary,p] binary := Seq.top
  have r := (Seq.mp.liftTree evaluate).mp (Seq.pair h.first.weak b.second)
  exact (Seq.obtainEx h.second r (fresh (by decide)) (by decide)).intro.proof

private def data := conj Stage.origin (conj (neg (eq g I)) (hit 70))
private def ctx := [succAt 0 70,vacuous 0,data]
private def predecessor := conj (succAt 150 70) (Orbit.atUnit 150)

/-- The only possible predecessor of the numeral one is the empty set. -/
private def atOrigin : Seq (predecessor::ctx) (eq g I) := by
  let Γ := predecessor::ctx
  have p : Seq Γ predecessor := Seq.top
  have s : Seq Γ (succAt 0 70) := Seq.top.weak
  have z : Seq Γ (vacuous 0) := Seq.top.weak.weak
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have t : Seq Γ (iff (mem 150 70) (le 150 150)) := p.first.inst 150 (by decide)
  have m := t.second.mp (Seq.intro (Seq.ax (.refl 150)))
  have a : Seq Γ (iff (mem 150 70) (le 150 0)) := s.inst 150 (by decide)
  have n : Seq Γ (neg (mem 150 0)) := z.inst 150 (by decide)
  have u : Seq Γ (Orbit.atUnit 0) := eqMove ((a.first.mp m).mp n) p.second (by decide)
  have r : Seq Γ (imp (vacuous 0)
      (conj (edge Orbit.Q 0 g) (conj (all 15 (imp (edge Orbit.Q 0 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 0 15) (eq 15 g)))))) := h.first.inst 0 (by decide)
  have b : Seq Γ (imp (Orbit.atUnit 0) (eq I g)) :=
    (r.mp z).second.first.inst I (by decide)
  exact reverse (b.mp u)

private def originContradiction : Seq ctx (eq g I) := by
  have h : Seq ctx data := Seq.top.weak.weak
  have s : Seq ctx (succAt 0 70) := Seq.top
  have t : Seq ctx (iff (mem 0 70) (le 0 0)) := s.inst 0 (by decide)
  have m := t.second.mp (Seq.intro (Seq.ax (.refl 0)))
  let a := conj (vacuous 70) (eq I I)
  have z : Seq (a::ctx) (neg (mem 0 70)) :=
    (Seq.top : Seq (a::ctx) a).first.inst 0 (by decide)
  have e := h.second.second.mp (Seq.deny m.weak z)
  exact Seq.obtainEx e atOrigin (fresh (by decide)) (by decide)

private def excludeEarlier : Rule data (neg (isOne 70)) := by
  have h : Seq ctx data := Seq.top.weak.weak
  have n := Seq.deny originContradiction h.second.first
  have r := Seq.gen 0 n.intro (fresh (by decide))
  exact (Seq.deny r.weak Seq.top).intro.proof

def notOne : Rule counted (neg (isOne 70)) := by
  have h : Seq [counted] counted := Seq.top
  have d : Seq [counted] Reduction.data := h.first.first.first
  have o := d.second.second.second.first.first.second.second
  have g' := (Seq.mp.liftTree RightPower.generator).mp d
  have k : Seq [counted] data := Seq.pair o (Seq.pair g' h.second.first.second.second.first)
  exact ((Seq.mp.liftTree excludeEarlier).mp k).intro.proof

private def positive : Rule (conj (inductiveAtZero.change 0 1) (neg (vacuous 1)))
    Witness.positive := by
  let p := conj (inductiveAtZero.change 0 1) (neg (vacuous 1))
  have h : Seq [p] p := Seq.top
  have k : Seq [p] (imp (inductiveAtZero.change 0 1) (OrbitCover.interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have z : Seq [p] (imp (vacuous 0) (le 0 1)) := (k.mp h.first).first.inst 0 (by decide)
  have e : Seq [p] (ex 0 (vacuous 0)) := Seq.ax .empty
  have w : Seq [vacuous 0,p] (vacuous 0) := Seq.top
  have m : Seq [vacuous 0,p] (mem 0 1) := by
    have t : Seq [neg (mem 0 1),vacuous 0,p] (vacuous 1) :=
      eqMove ((z.weak.mp w).weak.mp Seq.top) w.weak (by decide)
    exact Seq.raa t h.second.weak.weak
  have b : Seq [vacuous 0,p] Witness.positive := by
    apply Seq.deny (Seq.pair w m).weak
    let u := all 3 (neg (conj (vacuous 3) (mem 3 1)))
    exact (Seq.top : Seq [u,vacuous 0,p] u).inst 0 (by decide)
  exact (Seq.obtainEx e b (fresh (by decide)) (by decide)).intro.proof

private def candidate := conj (nat 1) (pow2 1 70)

/-- Substitution does not traverse the multiplication test in the
kernel when neither argument of that test is being changed. -/
private theorem idle {x : Nat} (y : Nat) (p : Formula) (h : p.occurs x = false) :
    p.change x y = p := by
  induction p with
  | eq i j | mem i j =>
    simp [occurs] at h
    simp [change,Ne.symm h.1,Ne.symm h.2]
  | neg p ih => exact congrArg neg (ih h)
  | imp a b ha hb =>
    simp only [occurs,Bool.or_eq_false_iff] at h
    simp only [change,ha h.1,hb h.2]
  | all i p ih =>
    by_cases e : i = x
    · simp [change,e]
    · have w : p.occurs x = false := by simpa [occurs,Ne.symm e] using h
      simp [change,e,ih w]

private def inner := all 162 (imp (succAt 161 162)
  (all 163 (imp (OpenB.read (B.ArithGraph.entry (160 : Fin 164) 161 163))
    (all 164 (imp (OpenB.read (B.ArithGraph.entry (160 : Fin 165) 162 164))
      (OpenB.read (B.ArithGraph.multiplication (163 : Fin 165) 158 164)))))))

private def frame (i : Fin 160) (z : Fin 161) (t : Formula) :=
  conj (nat i) (ex 158 (conj (OpenB.read (B.ArithGraph.numeral 2 (158 : Fin 160)))
    (conj (nat 158) (conj (nat i) (ex 160
      (conj (OpenB.read (B.ArithGraph.pairsOnly (160 : Fin 161) i.castSucc))
        (conj (OpenB.read (B.ArithGraph.totalSingle (160 : Fin 161) i.castSucc))
          (conj (OpenB.read (B.ArithGraph.starts
            (fun _ a => B.ArithGraph.numeral 1 a) (158 : Fin 161) 160))
            (conj (all 161 (imp (mem 161 i.val) t))
              (OpenB.read (B.ArithGraph.entry (160 : Fin 161) i.castSucc z)))))))))))

private theorem atSeventy : (imp (image 110 111) (dyadic 111)).change 111 70 =
    imp (image 110 70) (dyadic 70) := by
  have e (t : Formula) :
      (imp (image 110 111) (ex 156 (frame 156 111 t))).change 111 70 =
        imp (image 110 70) (ex 156 (frame 156 70 (t.change 111 70))) := rfl
  have u := e inner
  rw [idle 70 inner (x:=111) (by decide)] at u
  exact u

private theorem atExponent : (neg candidate).change 1 156 = neg (conj (nat 156) (pow2 156 70)) := by
  have e (t : Formula) : (neg (frame 1 70 t)).change 1 156 =
      neg (frame 156 70 (t.change 1 156)) := rfl
  have u := e inner
  rw [idle 156 inner (x:=1) (by decide)] at u
  exact u

private def identityPower : Rule (conj initial classified) (dyadic 70) := by
  let p := conj initial classified
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (imp (image 110 70) (dyadic 70)) := by
    have z := h.second.spec.inst 70 (by decide)
    rw [atSeventy] at z
    exact z
  have d : Seq [p] (dyadic 70) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    exact u.weak.mp Seq.top.first
  exact d.intro.proof

private def rename : Rule (dyadic 70) (ex 1 candidate) := by
  let a := all 1 (neg candidate)
  have h : Seq [a,dyadic 70] a := Seq.top
  have u : Seq [a,dyadic 70] (neg (conj (nat 156) (pow2 156 70))) :=
    by
      have v := h.inst 156 (by decide)
      rw [atExponent] at v
      exact v
  exact (Seq.deny (Seq.gen 156 u (fresh (by decide))) Seq.top.weak).intro.proof

private def verify : Rule (conj counted candidate) level := by
  let p := conj counted candidate
  have h : Seq [p] p := Seq.top
  have n : Seq [p] (inductiveAtZero.change 0 1) := Alpha.convert h.second.first (by decide)
  have z : Seq [p] (neg (vacuous 1)) := by
    have q : Seq [vacuous 1,p] (isOne 70) :=
      (Seq.mp.liftTree zeroPower).mp (Seq.pair Seq.top h.second.second.weak)
    exact Seq.deny q ((Seq.mp.liftTree notOne).mp h.first.weak)
  have b := (Seq.mp.liftTree positive).mp (Seq.pair n z)
  exact (Seq.pair n (Seq.pair b h.second.second)).intro.proof

def choose : Rule measured (ex 1 (conj measured level)) := by
  have h : Seq [measured] measured := Seq.top
  have f := Seq.pair h.first.second.first h.second.first
  have d := (Seq.mp.liftTree (cut identityPower rename)).mp f
  have b : Seq [candidate,measured] level :=
    (Seq.mp.liftTree verify).mp (Seq.pair h.first.first.weak Seq.top)
  have w := Seq.witness 1 (Seq.pair h.weak b)
  exact (Seq.obtainEx d w (fresh (by decide)) (by decide)).intro.proof

end PositiveLevel

/-- P08, with the original measured orbit still in scope. -/
def exponent : Rule measured (ex 1 (conj measured level)) := PositiveLevel.choose

end LTF.UP1
