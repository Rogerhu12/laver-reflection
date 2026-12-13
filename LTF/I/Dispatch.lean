import LTF.I.Cases
import LTF.I.Lines

/-! Active suffixes use the fixed binary proof checker. Expose the
syntactic case split separately from each local satisfaction rule. -/
namespace LTF.I.Lines
open Laver.Arith
open F.Internal
open A.Model

private def either (a b : Form 7) : Form 7 := .imp (.neg a) b
def heads : Form 7 :=
  either (Instruction.logical (.var 0)) (either (Instruction.zf (.var 0))
    (either (Instruction.scheme (.var 0)) (either (Instruction.mp (.var 0))
      (Instruction.gen (.var 0)))))

/-- B's open sequent. It mentions only the tape, with six unused slots.
The interpretation on ordinary codes is Instruction.classify. -/
def Classify : Prop :=
  Proof [] (.imp (.ex (B.prfAt (.var 1) (.var 0) : Form 8)) heads)

def table (truth : Form 7) : G.Derivation.Lines 6 where
  prior := Code.below (valid truth)
  valid := valid truth
  logic := .and active (Instruction.logical (.var 0))
  zf := .and active (Instruction.zf (.var 0))
  instanceE := .and active (Instruction.scheme (.var 0))
  mp := .and active (Instruction.mp (.var 0))
  gen := .and active (Instruction.gen (.var 0))

theorem dispatch (truth : Form 7) (Γ : Context 7) (h : Classify) :
    Proof Γ (table truth).casesAt := by
  apply consequence
  intro M _ _ ρ _
  simp only [G.Derivation.Lines.casesAt, table, sat, sat_and]
  intro log ax sch mp gen
  by_cases yes : sat ρ active
  · have check := ((sat_and ..).mp yes).2
    have cut := sound h ρ check
    simp only [heads, either, sat] at cut
    by_cases l : sat ρ (Instruction.logical (.var 0))
    · exact log ⟨yes,l⟩
    by_cases z : sat ρ (Instruction.zf (.var 0))
    · exact ax ⟨yes,z⟩
    by_cases e : sat ρ (Instruction.scheme (.var 0))
    · exact sch ⟨yes,e⟩
    by_cases m : sat ρ (Instruction.mp (.var 0))
    · exact mp ⟨yes,m⟩
    exact gen ⟨yes,cut l z e m⟩
  · intro tail q hq
    exact (yes ((sat_and ..).mpr ⟨tail,(sat_ex ..).mpr ⟨q,hq⟩⟩)).elim

/-- The table and its interpretation remain outside all case splits. -/
structure Reading where
  plan : Plan
  truth : Form 7
  level : Form 9

namespace Reading
variable (r : Reading)

def context := (table r.truth).ctx r.plan.localCtx

def Logical : Prop := Proof r.context (.imp (table r.truth).logic (valid r.truth))
def ZF : Prop := Proof r.context (.imp (table r.truth).zf (valid r.truth))
def Apply : Prop := Proof r.context (.imp (table r.truth).mp (valid r.truth))
def Generalize : Prop := Proof r.context (.imp (table r.truth).gen (valid r.truth))

/-- Slots m,t,z,r,i,d,a,b. The active tag identifies this particular
numeral instance in the tape, before descending through the levels. -/
def selected : Context 8 :=
  Instruction.schemeAt (.var 1) (.var 0) :: raiseCtx (active :: r.context)

def height : Term 8 := .add (.var 0) (.num 3)
def Back : Prop := Proof r.selected (G.Derivation.backward r.level)
def Base : Prop := Proof r.selected (.imp (r.level.inst (.num 0)) (valid r.truth).lift)
def Read : Prop := Proof (interpreted r.truth :: r.plan.localCtx) matrixOK

theorem instanceE (top : Proof r.selected (r.level.inst height))
    (down : r.Back) (bottom : r.Base) :
    Proof r.context (.imp (table r.truth).instanceE (valid r.truth)) := by
  have atZero := G.Derivation.descend r.level height down top
  have applied : Proof r.selected (valid r.truth).lift := Proof.mp bottom atZero
  have single : Proof (active :: r.context)
      (.imp (Instruction.scheme (.var 0)) (valid r.truth)) := by
    apply Proof.intro
    apply Proof.exE (.here _ _)
    apply applied.weak
    intro f hf
    rcases List.mem_cons.mp hf with eq|mem
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (.tail _ mem)
  have input := Proof.here (table r.truth).instanceE r.context
  exact .intro ((((Proof.intro single).more _).mp input.fst).mp input.snd)

theorem readMatrix (checks : Classify) (log : r.Logical) (zf : r.ZF)
    (top : Proof r.selected (r.level.inst height)) (down : r.Back) (bottom : r.Base)
    (mp : r.Apply) (gen : r.Generalize) (read : r.Read) : r.plan.Matrix := by
  have deriv : (table r.truth).Local r.plan.localCtx :=
    ⟨base _ _,dispatch _ _ checks,log,zf,r.instanceE top down bottom,mp,gen,append _ _⟩
  have result := conclude (p := r.plan) (truth := r.truth)
    ((table r.truth).allLines deriv)
  exact r.plan.localToList ((Proof.intro read).mp result)

end Reading
end LTF.I.Lines
