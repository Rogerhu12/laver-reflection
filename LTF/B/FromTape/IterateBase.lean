import LTF.B.FromTape.IterateMove
import LTF.B.FromTape.OperationGraphIndex

/-! The initial value of multiplication is zero. The initial
value of exponentiation is one. The latter has a compact numeral
test on the implementation side. -/
namespace LTF.B.FromTape.Iterate.Base
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow same compact negate under)
open Body.Witness.Index (sound)
open Move (High)

private def naturalZero : Arrow (vacuous 21) (nat 21) := by
  have h : Seq [] (Induction.base LTF.C.Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natBase
  exact (h.inst 21 (by decide)).proof

def zero : Cycle.SeedData (vacuous 21) (vacuous 21) :=
  ⟨same _,same _,naturalZero⟩

def one := ex 22 (conj (vacuous 22) (Formula.succAt 22 21))
def numeral := neg (all 22 (imp (vacuous 22) (neg (Formula.succAt 22 21))))

private def contract : Arrow one numeral := by
  let t := imp (vacuous 22) (neg (Formula.succAt 22 21))
  have d : Seq [t] (neg (neg t)) := Seq.deny Seq.top.weak Seq.top
  exact negate (under 22 d.intro.proof)

private def naturalOne : Arrow one (nat 21) := by
  let b := conj (vacuous 22) (Formula.succAt 22 21)
  have h : Seq [one] (ex 22 b) := Seq.top
  have a : Seq [b,one] b := Seq.top
  have z : Seq [b,one] (Induction.base LTF.C.Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natBase
  have s : Seq [b,one] (Induction.step LTF.C.Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natStep
  have x : Seq [b,one] (nat 22) := (z.inst 22 (by decide)).mp a.first
  have y : Seq [b,one] (nat 21) :=
    (((s.inst 22 (by decide)).mp x).inst 21 (by decide)).mp a.second
  exact (Seq.obtainEx h y (fresh (by decide)) (by decide)).intro.proof

def unit : Cycle.SeedData one numeral :=
  ⟨contract,compact 22 _ _,naturalOne⟩

def rawPlus := fromB (GraphTemplate.addZ 31 0 32 40)
def targetPlus := fromB (B.ArithGraph.addition (31 : Fin 40) 0 32).body

private def initial : High (fromB rawAdd) Assemble.implementation := by
  have f : Arrow (nat 31) Plus.xArg := specialize 0 31 Natural.towardsOriginal (by decide)
  let Δ := [fromB rawAdd,Cycle.vars]
  have h : Seq Δ Cycle.vars := Seq.top.weak
  have x := (Seq.mp.liftTree f).mp h.first
  have y := (Seq.mp.liftTree Natural.towardsOriginal).mp h.second
  have b : Seq Δ Plus.source := x.pair (y.pair Seq.top)
  have k := (Seq.mp.liftTree Plus.convert).mp b
  have z := ((Seq.mp.liftTree Reverse.result).mp k).second
  have r : Seq [Assemble.implementation] Reverse.conclusion :=
    (Seq.mp.liftTree Reverse.result).mp Seq.top
  exact ⟨k.intro.intro.proof,r.first.intro.proof,z.intro.intro.proof⟩

/-- The implementation's fresh scope starts at 33; the target's starts
at 40. The free graph arguments stay 31, 0 and 32. -/
private theorem implementationNames :
    Body.Witness.Index.indices id Assemble.implementation =
      Body.Witness.Index.indices id targetPlus :=
  OperationIndex.addition (31 : Fin 33) 0 32 (31 : Fin 40) 0 32
    id id rfl rfl rfl

def plus : High rawPlus targetPlus :=
  Move.matchBoth initial rfl implementationNames

#print axioms zero
#print axioms unit
#print axioms plus

end LTF.B.FromTape.Iterate.Base
