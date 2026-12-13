import LTF.I.Upper
import LTF.I.Translate
import LTF.I.Trial
import LTF.I.Payload
import LTF.B.Verifier
import LTF.F.Endpoint
import LTF.A.Residual

/-! The sentence has no parameters. In particular the choice of a pure
ZF tape does not change the proof predicate in this statement. -/
namespace LTF.I
open Laver.Arith
open F.Internal

def fixedBackend : A.Outer.Backend :=
  ⟨translation Translate.ordinary, B.scanForm⟩

def reflection : Form 0 := A.Outer.RFN fixedBackend
def target : Prop := PA (.iff ltSentence reflection)

def datum : Triple := F.Endpoint.data A.Outer.shape (A.Outer.checked fixedBackend)
  A.Outer.payload D.Internal.Supply.trial5 witnessBound

theorem slots : datum = triple fixedBackend Trial.atTriple witnessBound := rfl
theorem sameSentence : datum.rfn = reflection := rfl
theorem sameSupply : datum.supply = D.Internal.Supply.supply5 := rfl

/-- Audit of the *whole* proof predicate. This is never used as
a derivation on a symbolic input. -/
theorem verifier (d q : Nat) :
    A.Outer.denotes fixedBackend.prfTE d q ↔ B.Prf_TE d q = true :=
  B.scanForm_spec (push d (push q empty))

def translated (r q : Nat) : Prop :=
  (∃ k, FixedInstance k r ∧ q = B.sigmaCode k) ∨
  ((¬ ∃ k, FixedInstance k r) ∧
    B.Internal.Horn.Derivation Translate.program (B.node 6 [r,q]))

theorem translation_spec (r q : Nat) :
    A.Outer.denotes fixedBackend.translate r q ↔ translated r q := by
  rw [fixedBackend, translation_eval, Translate.ordinary_spec]
  rfl

theorem reflection_spec :
    reflection.eval empty ↔ ∀ b a d,
      A.formSigma1 b (A.Code.length a) = true ∧
      (∃ q, translated (A.substCode b a) q ∧ B.Prf_TE d q = true) →
      A.trSigma1 b a := by
  rw [reflection, A.Outer.rfn_spec]
  simp only [translation_spec, verifier]

/-- D's synchronized coordinates are needed before packing. -/
def Coordinates : Prop := PA D.Internal.Supply.dataSentence
def TwoDrops : Prop := PA A.Outer.DropTwo
def MatrixTruth : Prop := PA A.Outer.MatrixEquation

theorem trials (d : Coordinates) : PA datum.supply :=
  D.Internal.Supply.packTriple.mp d

theorem symbolic (cut : TwoDrops) (bd : MatrixTruth) : SymbolicTruth :=
  A.Outer.truth_of_matrix cut bd

/-- Proof auxiliaries. They occur neither in the PA sentence nor in
the checker, failure predicate, valuation bound or payload. -/
structure Schedule where
  item : Form 5
  tests : Form 5
  enough : Form 4
  values : Form 6
  chain : Trace.Chain 7

namespace Schedule
variable (s : Schedule)

def diagram : Triple.Diagram :=
  ⟨s.item, s.tests, s.enough, s.values, prefixOK, matrixOK⟩

def batch := datum.batch s.diagram
def atList := Trace.valueCtx datum s.diagram

/-- No use of LT in the finite argument. -/
def bad : Context 3 := [datum.fails, datum.accepted]

def Length : Prop := Proof bad (.ex s.enough)
def Items : Prop := Proof bad s.batch.each
def Start : Prop := Proof bad s.batch.init
def Extend : Prop := Proof bad s.batch.merge
def ReadList : Prop :=
  Proof bad (.all (.all (.imp (datum.finalAt s.diagram) (.ex s.values))))
def Small : Prop := Proof s.atList witnessBound
def Zero : Prop := Proof s.atList (.all s.chain.base)
def Down : Prop := Proof s.atList (.all s.chain.down)
def Move : Prop := Proof s.atList (.all s.chain.succ)
def Tail : Prop := Proof s.atList (.imp (.all (.all s.chain.correct)) prefixOK)
def Matrix : Prop := Proof s.atList matrixOK

theorem includeBad {p : Form 3} (h : Proof bad p) : Proof datum.counter p := by
  apply h.weak
  intro a ha
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem read {p : Form 6} (h : Proof s.atList p) :
    Proof datum.counter (datum.atValue s.diagram p) :=
  .gen (.gen (.gen (.intro (.intro h))))

theorem rules (len : s.Length) (one : s.Items) (nil : s.Start) (step : s.Extend)
    (readList : s.ReadList) (small : s.Small) (zero : s.Zero)
    (down : s.Down) (move : s.Move) (tail : s.Tail) (matrix : s.Matrix) :
    datum.Rules s.diagram where
  length := includeBad len
  items := includeBad one
  nil := includeBad nil
  step := includeBad step
  readList := includeBad readList
  small := s.read small
  numerals := Payload.suffixesOfTrace datum s.diagram pieces s.chain zero down move tail
  matrix := s.read matrix
  parse := Payload.parsed datum s.diagram pieces rfl rfl rfl

theorem lower (d : Coordinates) (len : s.Length) (one : s.Items) (nil : s.Start)
    (step : s.Extend) (readList : s.ReadList) (small : s.Small) (zero : s.Zero)
    (down : s.Down) (move : s.Move) (tail : s.Tail) (matrix : s.Matrix) :
    PA (.imp ltSentence reflection) :=
  F.Endpoint.reflect A.Outer.shape (A.Outer.checked fixedBackend) A.Outer.payload
    Trial.atTriple witnessBound s.diagram
    (s.rules len one nil step readList small zero down move tail matrix) (trials d)

end Schedule
end LTF.I
