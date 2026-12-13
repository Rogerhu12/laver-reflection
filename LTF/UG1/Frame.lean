import LTF.UG1.Copy
import LTF.UG1.Limit
import LTF.UG1.Levels
import LTF.UG1.Maps
import LTF.UG1.Include
import LTF.UG1.Stage
import LTF.UG1.Exit

/-! Standalone G01–G07 tape. Keep the original two predecessor tests
and bind the rank and map witnesses once around the entire frame.
No G08–G42 or arithmetic record is used here.

The larger sequents are split as follows. Budgets count approximate
source lines, before the next split at twice the stated budget.

* G02. Limit.assemble composes prepare, along, endpoints and finish
  (450) with fromTruth (500), using the three-slot supply (200)
  and the code and assignment laws in LimitLanguage through
  LimitUpdate (550).
* G05. Include.finish uses the critical layer and induction (500),
  pointwise agreement and identity readback (450), the raw comparison
  and its transport (450), and the Absolute modules for typed graph
  tests (500), syntax and naturality (950), truth graphs (700) and
  rank closure (250).
* G06. Rel.fromStageImage uses the hierarchy transport in the Stage
  modules (800), the padded tuple comparison (750), relativization
  through RelQuantifier (1100) and the two signed evaluations
  from RelBound through RelSupply (1300).
* Shared. Fixed.move composes the fixed syntax rules (700) with
  FixedNames, FixedTuple and the final two-parameter evaluation (650).
  The variable stock of this compiler is used only for fixed tests.
  The arity in the inclusion and restriction statements is quantified
  in the object language.
-/
namespace LTF.UG1.Frame
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
set_option maxRecDepth 16384

def laws : Rule restricted frame :=
  U1.keep (U1.both includeLevels (U1.both restrictMap exitCut))

private def lift {p q : Formula} (d : Rule p q) :
    (xs : List Nat) → Rule (Height.block xs p) (Height.block xs q)
  | [] => d
  | x :: xs => LTF.C.Hilbert.Stage.liftEx x (lift d xs)

def body := Height.block names (Height.block [30,91] (Height.block [92,53] frame))
def goal := Statement.backwards body

def build : Rule (Height.block names seed) body :=
  lift (U1.cut (U1.cut (U1.keep limit) levelsAt)
    (lift (U1.cut maps (lift laws [92,53])) [30,91])) names

def opened : Seq OpenB.context goal := by
  have d : Seq base copyGoal := LTF.UG1.copy.intro.mp Geometry.recovered.weak.weak
  have e : Seq base goal := (Seq.mp.liftTree (underBackwards build)).mp d
  have f := e.intro.mp AppliedCut.collect.weak
  have a : Seq OpenB.context OpenB.iteration := Seq.top.weak.weak.weak
  have b : Seq OpenB.context OpenB.sequenceMap := Seq.top.weak.weak.weak.weak
  have c : Seq OpenB.context OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  exact f.intro.mp ((Seq.mp.liftTree OpenB.tailProof).mp (Seq.pair c (Seq.pair b a)))

/-- Check all free slots in a single traversal of the formula. -/
private def scopedAt (xs : List Nat) : Formula → Bool
  | .eq x y | .mem x y => decide (x ∈ xs) && decide (y ∈ xs)
  | .neg p => scopedAt xs p
  | .imp p q => scopedAt xs p && scopedAt xs q
  | .all i p => scopedAt (i :: xs) p

private theorem noEscape (p : Formula) (xs : List Nat) (v : Nat)
    (ok : scopedAt xs p = true) (h : v ∉ xs) : p.occurs v = false := by
  induction p generalizing xs with
  | eq x y | mem x y =>
    simp only [scopedAt, Bool.and_eq_true, decide_eq_true_eq] at ok
    have vx : v ≠ x := fun e => h (e.symm ▸ ok.1)
    have vy : v ≠ y := fun e => h (e.symm ▸ ok.2)
    simp [occurs,vx,vy]
  | neg p ih => exact ih xs ok h
  | imp p q lp rq =>
    simp only [scopedAt, Bool.and_eq_true] at ok
    simp [occurs,lp xs ok.1 h,rq xs ok.2 h]
  | all i p ih =>
    by_cases e : v = i
    · simp [occurs,e]
    · have u : v ∉ i::xs := by simp [e,h]
      simp [occurs,ih (i::xs) ok u]

set_option maxHeartbeats 5000000 in
private theorem scope : scopedAt [0] goal = true := by decide +kernel

theorem unary : OpenB.UnaryGoal goal :=
  fun v hv => noEscape goal [0] v scope (by simpa using hv)

def sentence := Statement.specializes (fromB B.embedding.body) goal
def tree : Tree sentence := OpenB.specialize unary opened
def tape : Checked sentence := compile tree

theorem correct : B.check .zf tape.val (toB sentence) = true := tape.property
theorem prf : B.Prf .zf (code tree) (toB sentence).code = true := checked tree

end LTF.UG1.Frame
