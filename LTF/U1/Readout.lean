import LTF.U1.Orbit

/-! Transport an indexed product to the actual arithmetic certificate.
The same numeral, level, code and length occur in every observation. -/
namespace LTF.U1.Arithmetic
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open Laver.Arith.Term (var)

def represents (a b c : Nat) := ex 130 (ex 131 (ex 132
  (conj (left a 130) (conj (left b 131) (conj (left c 132) (Stage.mul 130 131 132))))))
def rowCol := conj (mem 120 70) (mem 121 70)
def inside := conj rowCol (mem 122 70)
def total := all 120 (all 121 (imp rowCol (ex 122 (conj (mem 122 70)
  (conj (represents 120 121 122)
    (all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq 122 123)))))))))
def one := OpenB.read (B.ArithGraph.numeral 1 (124 : Fin 160))
def zero := vacuous 125
def next := all 120 (imp (mem 120 70) (all 124 (imp one (all 125 (imp zero
  (all 126 (imp (succAt 120 126)
    (conj (imp (mem 126 70) (represents 120 124 126))
      (imp (eq 126 70) (represents 120 124 125))))))))))
def ld := all 120 (all 121 (all 122 (imp inside
  (ex 123 (ex 124 (ex 125 (ex 126
    (conj (mem 123 70) (conj (mem 124 70) (conj (mem 125 70) (conj (mem 126 70)
      (conj (represents 121 122 123) (conj (represents 120 121 124)
      (conj (represents 120 122 125)
      (conj (represents 120 123 126) (represents 124 125 126))))))))))))))))
def safeRow := all 124 (imp one (all 125 (imp zero (all 121
  (imp (mem 121 72) (imp (pos 121) (neg (represents 124 121 125))))))))
def indexed := conj sized (conj total (conj next (conj ld safeRow)))

/-- Existence, natural range and uniqueness for a specific B graph. -/
def graphLaw (f : B.ArithGraph.Ternary) := all 140 (all 141
  (imp (conj (nat 140) (nat 141)) (ex 142 (conj (nat 142)
    (conj (OpenB.read (f (140 : Fin 160) 141 142))
      (all 143 (imp (OpenB.read (f (140 : Fin 160) 141 143)) (eq 142 143))))))))
def addLaw := graphLaw B.ArithGraph.addition
def mulLaw := graphLaw B.ArithGraph.multiplication
def powLaw := graphLaw B.ArithGraph.exponentiation
def laws := conj addLaw (conj mulLaw powLaw)
def arithmetic := conj indexed laws

def env (i : Fin 5) : Fin 160 :=
  if i = 0 then 70 else if i = 1 then 2 else if i = 2 then 120
  else if i = 3 then 121 else 122
def digit := OpenB.read (B.ArithGraph.formula
  (Laver.Arith.cellF (var 0) (var 1) (var 2) (var 3) (var 4)).toForm env)
def onTable (p : Formula) := all 120 (all 121 (all 122 (imp inside p)))
def encode := onTable (imp (represents 120 121 122) digit)
def decode := onTable (imp digit (represents 120 121 122))
def small := ex 134 (ex 135 (ex 136 (conj (succAt 70 134)
  (conj (OpenB.read (B.ArithGraph.multiplication (70 : Fin 160) 70 135))
    (conj (OpenB.read (B.ArithGraph.exponentiation (134 : Fin 160) 135 136))
      (mem 2 136))))))
def packed := conj arithmetic (conj (Statement.inductiveAtZero.change 0 2) (conj small encode))
def exactCode := conj packed decode

structure CodeInputs where
  totality : Rule sized total
  increment : Rule sized next
  distributivity : Rule sized ld
  noZero : Rule sized safeRow
  addition : Tree addLaw
  multiplication : Rule addLaw mulLaw
  exponentiation : Rule mulLaw powLaw
  digits : Rule arithmetic (ex 2 packed)
  uniqueDigit : Rule packed decode
  smallCode : Rule packed Witness.smallCode
  cells : Rule packed Witness.cells
  generator : Rule packed Witness.generator
  distrib : Rule packed Witness.distrib
  large : Rule sized Witness.large
  noEarly : Rule exactCode Witness.noEarly

def indexTable (a : CodeInputs) : Rule sized indexed :=
  keep (both a.totality (both a.increment (both a.distributivity a.noZero)))

def calculations (a : CodeInputs) : Tree laws := by
  have x : Seq [] addLaw := ⟨a.addition⟩
  have y : Seq [] mulLaw := ⟨a.multiplication.mp a.addition⟩
  exact (Seq.pair x (Seq.pair y ⟨a.exponentiation.mp y.proof⟩)).proof

def applyLaws (a : CodeInputs) : Rule sized arithmetic :=
  both (indexTable a) (Tree.mp (.leaf (.const laws sized)) (calculations a))

def certificate (a : CodeInputs) : Rule packed Witness.witnesses := by
  have p : Seq [packed] packed := Seq.top
  have d : Seq [packed] sized := p.first.first.first
  have levelFacts := d.second.first
  have t := (Seq.mp.liftTree (both a.cells (both a.generator a.distrib))).mp p
  have k := (Seq.mp.liftTree a.large).mp d
  have e := (Seq.mp.liftTree (cut (keep a.uniqueDigit) a.noEarly)).mp p
  have u : Seq [packed] Witness.checks :=
    Seq.pair ((Seq.mp.liftTree a.smallCode).mp p) (Seq.pair t (Seq.pair k e))
  exact (Seq.pair levelFacts.first (Seq.pair p.second.first
    (Seq.pair levelFacts.second.first u))).intro.proof

def goal := fromB B.sigmaHat.body

theorem unary : OpenB.UnaryGoal goal := by
  intro i hi
  rw [goal, ← occurs_toB, roundtrip]
  exact B.sigmaHat.closed i hi

def toSigma (a : CodeInputs) : Rule sized goal :=
  cut (applyLaws a) (cut a.digits (forgetOne 2 (unary 2 (by decide))
    (cut (certificate a) Witness.introduce)))

def readOrbit (a : OrbitInputs) (b : CodeInputs) : Rule orbit goal := by
  have i := cut a.bound (forgetOne 72 (unary 72 (by decide)) (toSigma b))
  have j := cut a.exponent (forgetOne 1 (unary 1 (by decide)) i)
  have k := cut a.row (forgetOne 71 (unary 71 (by decide)) (cut (measure a) j))
  exact cut a.first (forgetOne 70 (unary 70 (by decide)) k)

def readTree (a : OrbitInputs) (b : CodeInputs) : Tree Direct.readout := by
  have f : Rule Bundle.facts goal := cut start (readOrbit a b)
  have t : Rule Direct.enriched goal := cut Bundle.derive (forgetBind unary f 58)
  exact Tree.generalize 0 (Tree.mp (.leaf (.const (imp Direct.enriched goal)
    Statement.inductiveAtZero)) t)

def readout (a : OrbitInputs) (b : CodeInputs) : Checked Direct.readout :=
  compile (readTree a b)

end LTF.U1.Arithmetic
