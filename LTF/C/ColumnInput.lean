import LTF.C.C2
import LTF.C.ColumnSetup

/-! Cut the construction of every column into the point-sequence
reduction. The new premise contains neither R nor the recognition rule.
It still requires the trace algebra, the segment laws, the interpolation
witnesses and the orbit and critical-sequence constructions. -/
namespace LTF.C.Hilbert.C2.Raw
open Formula LTF OpenB DirectRules

def input := Stage.bind ColumnSetup.setup 76
def answer := input.change 0 80
def needed := guards (quantify PointSequence.vars (imp C2.matrix answer))
def remaining := universal (imp ChainTail.result (imp C2.facts needed))

private def hide : (n : Nat) → Tree (imp (Stage.bind ColumnSetup.setup n) LocalProduct.input)
  | 0 => ColumnSetup.build
  | n+1 => (OpenB.hide (Γ:=[]) (p:=Stage.bind ColumnSetup.setup n)
      (q:=LocalProduct.input) (n+1) ⟨hide n⟩ (by simp [Fresh])
      (LocalProduct.free _ (Nat.succ_ne_zero n))).intro.proof

private def specialize : Tree (imp answer C2.answer) := by
  have h : Seq [] (all 0 (imp input LocalProduct.input)) := ⟨Tree.generalize 0 (hide 76)⟩
  exact (h.inst 80 (by decide +kernel)).proof

private def underImp {p q : Formula} (a : Formula) (d : Tree (imp p q)) :
    Tree (imp (imp a p) (imp a q)) := by
  have h : Seq [a,imp a p] (imp a p) := Seq.top.weak
  exact ((Seq.mp.liftTree d).mp (h.mp Seq.top)).intro.intro.proof

private def underVars {p q : Formula} (d : Tree (imp p q)) :
    (vs : List Nat) → Tree (imp (quantify vs p) (quantify vs q))
  | [] => d
  | i::is => underAll i (underVars d is)

private def underGuards {p q : Formula} (d : Tree (imp p q)) :
    Tree (imp (guards p) (guards q)) :=
  underAll 80 (underAll 81 (underImp (Statement.inductiveAtZero.change 0 80)
    (underImp (succAt 80 81) (underImp (succAt 81 0) d))))

def reduce : Tree (imp remaining C2.remaining) := by
  have d : Tree (imp needed C2.needed) :=
    underGuards (underVars (underImp C2.matrix specialize) PointSequence.vars)
  exact DirectRules.cut context 10
    (Seq.mp.liftTree (underImp ChainTail.result (underImp C2.facts d)))

def segment : Tree (imp remaining Direct.segmentInput) := by
  have h : Seq [remaining] C2.remaining := ⟨reduce⟩
  exact ((Seq.mp.liftTree C2.reduce).mp h).intro.proof

theorem segmentPrf : B.Prf .zf (code segment)
    (toB (imp remaining Direct.segmentInput)).code = true := checked segment

def finish (d : Checked remaining) : Checked Direct.segmentInput :=
  step (compile segment) d

def withTail (d : Checked remaining) (a : Checked Direct.readout) : B.UpperInput :=
  Direct.withTail (finish d) a

#check Height.oneStep
#print axioms Height.oneStep
#check HeightFibres.sourceClean
#print axioms HeightFibres.sourceClean
#check HeightFibres.record
#print axioms HeightFibres.record
#check HeightFibres.interpolate
#print axioms HeightFibres.interpolate
#check HeightCover.coverFromPool
#print axioms HeightCover.coverFromPool
#check ColumnProof.recognize
#print axioms ColumnProof.recognize
#check ColumnSet.build
#print axioms ColumnSet.build
#check Columns.build
#print axioms Columns.build
#check ColumnSetup.build
#print axioms ColumnSetup.build
#check segmentPrf
#print axioms segmentPrf
#check finish
#print axioms finish
#check withTail
#print axioms withTail
#print axioms Direct.newJoinPrf
end LTF.C.Hilbert.C2.Raw
