import LTF.C.Readout.Tape

/-! P01–P09 and D01–D15 at the checker boundary. Each leaf may be
delivered separately. Every field is a B.Tape checked in mode .zf. -/
namespace LTF.C.Hilbert.Readout.Tape
open Formula
open LTF.U1.Arithmetic

structure PeriodTapes where
  first : Arrow orbit (ex 70 (conj orbit length))
  row : Arrow (conj orbit length) (ex 71 counted)
  identity : Arrow counted initial
  half : Arrow counted halves
  classify : Arrow families classified
  rowImage : Arrow families (all 115 firstRow)
  shrink : Arrow families shorter
  exponent : Arrow measured (ex 1 (conj measured level))
  bound : Arrow (conj measured level) (ex 72 sized)

structure CodeTapes where
  totality : Arrow sized total
  increment : Arrow sized next
  distributivity : Arrow sized ld
  noZero : Arrow sized safeRow
  addition : Checked addLaw
  multiplication : Arrow addLaw mulLaw
  exponentiation : Arrow mulLaw powLaw
  digits : Arrow arithmetic (ex 2 packed)
  uniqueDigit : Arrow packed decode
  smallCode : Arrow packed Witness.smallCode
  cells : Arrow packed Witness.cells
  generator : Arrow packed Witness.generator
  distrib : Arrow packed Witness.distrib
  large : Arrow sized Witness.large
  noEarly : Arrow exactCode Witness.noEarly

def ofOrbitInputs (a : OrbitInputs) : PeriodTapes where
  first := compile a.first
  row := compile a.row
  identity := compile a.identity
  half := compile a.half
  classify := compile a.classify
  rowImage := compile a.rowImage
  shrink := compile a.shrink
  exponent := compile a.exponent
  bound := compile a.bound

def ofCodeInputs (a : CodeInputs) : CodeTapes where
  totality := compile a.totality
  increment := compile a.increment
  distributivity := compile a.distributivity
  noZero := compile a.noZero
  addition := compile a.addition
  multiplication := compile a.multiplication
  exponentiation := compile a.exponentiation
  digits := compile a.digits
  uniqueDigit := compile a.uniqueDigit
  smallCode := compile a.smallCode
  cells := compile a.cells
  generator := compile a.generator
  distrib := compile a.distrib
  large := compile a.large
  noEarly := compile a.noEarly

/-- Do the two image calculations on the same counted orbit. -/
def periodTape (a : PeriodTapes) : Period :=
  let m : Arrow counted families := keep (both a.identity a.half)
  let n : Arrow families measured := keep (both a.classify (both a.rowImage a.shrink))
  let t := chain (chain m n) (chain a.exponent (lift 1 a.bound))
  chain a.first (lift 70 (chain a.row (lift 71 t)))

def lawsTape (a : CodeTapes) : Checked laws :=
  let m := step a.multiplication a.addition
  pair a.addition (pair m (step a.exponentiation m))

def arithmeticTape (a : CodeTapes) : Arrow sized arithmetic :=
  let t := keep (both a.totality (both a.increment (both a.distributivity a.noZero)))
  both t (weaken sized (lawsTape a))

private def sizeOfCode : Arrow packed sized :=
  compile (Seq.top (Γ := []) (p := packed)).first.first.first.intro.proof

private def introduceChecks : Arrow (conj packed Witness.checks) Witness.witnesses := by
  have h : Seq [conj packed Witness.checks] (conj packed Witness.checks) := Seq.top
  have s : Seq [conj packed Witness.checks] sized := h.first.first.first.first
  have f := s.second.first
  exact compile (Seq.pair f.first (Seq.pair h.first.second.first
    (Seq.pair f.second.first h.second))).intro.proof

/-- Forward tests and the proposed zero cell share the same code.
Only the latter is checked through the reverse implication. -/
def certificate (a : CodeTapes) : Arrow packed Witness.witnesses :=
  let table := both a.cells (both a.generator a.distrib)
  let largeTest := chain sizeOfCode a.large
  let zeroTest := chain (keep a.uniqueDigit) a.noEarly
  let tests : Arrow packed Witness.checks :=
    both a.smallCode (both table (both largeTest zeroTest))
  chain (keep tests) introduceChecks

def digitTape (a : CodeTapes) : Digits :=
  chain (arithmeticTape a) (chain a.digits (lift 2 (certificate a)))

def assemble (a : PeriodTapes) (b : CodeTapes) : Checked Direct.readout :=
  readout (periodTape a) (digitTape b)

def fromTrees (a : OrbitInputs) (b : CodeInputs) : Checked Direct.readout :=
  assemble (ofOrbitInputs a) (ofCodeInputs b)

def upper (s : Checked Direct.prepared) (a : Period) (b : Digits) : B.UpperInput :=
  Direct.withStages s (readout a b)

theorem target (s : Checked Direct.prepared) (a : Period) (b : Digits) :
    B.check .zf (upper s a b).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (upper s a b).correct

theorem uses (s : Checked Direct.prepared) (a : Period) (b : Digits) :
    B.BasicPR (B.d (upper s a b)) ∧ ∀ k,
      B.Prf_TE (B.d (upper s a b) k) (B.sigmaCode k) = true ∧
      B.uses (B.generate (upper s a b) k) = [k+2] :=
  Direct.numeric s (readout a b)

theorem rows (s : Checked Direct.prepared) (a : Period) (b : Digits) :
    Laver.Arith.PA (B.withTarget.certified (upper s a b)) ∧
    Laver.Arith.PA (B.withLast.certified (upper s a b)) :=
  Direct.lastRows s (readout a b)

#check periodTape
#check digitTape
#check assemble
#check fromTrees
#print axioms assemble
#print axioms fromTrees
#print axioms target
#print axioms uses
#print axioms rows
end LTF.C.Hilbert.Readout.Tape
