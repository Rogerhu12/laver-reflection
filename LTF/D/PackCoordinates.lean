import LTF.D.Gather

/-! Fill the existing 31-field matrix with the extracted coordinates.
The consumer receives the original trial formula without any change. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (hide raise coordinates slots writeZ dataAtLength dataSentence)
variable {Γ : Context 32}

/-- The original low 20 slots each contain a cap, five upper digits,
the head, the block and the marks. The new low 10 slots contain just
the two groups of five newly selected digits. -/
def order : Laver.Arith.Sub 32 32 := fun i =>
  if i.val = 0 then var 10
  else if i.val ≤ 5 then var ⟨i.val-1, by omega⟩
  else if h : i.val ≤ 10 then var ⟨i.val+5, by omega⟩
  else if i.val ≤ 15 then var ⟨i.val-6, by omega⟩
  else var i

def sourceSlots : Laver.Arith.Sub 33 32 := fun i => (writeZ i).sub order
def restored : Laver.Arith.Sub 22 32 := fun i => (raise 22 5 i).sub (raise 27 5)

theorem recover (h : Proof Γ complete) : Proof Γ (requirements.sub restored) := by
  have k : Proof Γ ((requirements.sub (raise 22 5)).sub (raise 27 5)) := h.fst.fst
  rw [Supply.composed] at k
  exact k

theorem facts (h : Proof Γ complete) : Proof Γ (slots.facts.sub sourceSlots) :=
  (recover h).fst

def leftGoal : Form 32 :=
  (slots.w.left.dataF slots.w.H slots.w.s slots.w.M slots.w.T).sub sourceSlots
def rightGoal : Form 32 :=
  (slots.w.right.dataF slots.w.H slots.w.s slots.w.M slots.w.T).sub sourceSlots

theorem buildLeft (h : Proof Γ complete) : Proof Γ leftGoal := by
  have c := (recover h).snd.snd.snd.fst
  have d : Proof Γ (leftReadings.sub (raise 27 5)) := h.fst.snd
  unfold leftReadings at d
  rw [Supply.composed] at d
  exact .pair c.fst (.pair c.snd.fst (.pair d.snd.fst
    (.pair d.snd.snd (.pair d.fst c.snd.snd.snd.snd.snd))))

theorem buildRight (h : Proof Γ complete) : Proof Γ rightGoal := by
  have c := (recover h).snd.snd.snd.snd.fst
  have d := h.snd
  exact .pair c.fst (.pair c.snd.fst (.pair d.snd.fst
    (.pair d.snd.snd (.pair d.fst c.snd.snd.snd.snd.snd))))

theorem inputs (h : Proof Γ complete) : Proof Γ (slots.w.input.sub sourceSlots) := by
  have c := (recover h).snd
  exact .pair c.fst (.pair c.snd.fst (.pair (buildLeft h)
    (.pair (buildRight h) c.snd.snd.snd.snd)))

theorem filled (h : Proof Γ complete) : Proof Γ (coordinates.sub order) := by
  unfold coordinates
  rw [Supply.composed]
  exact .pair (facts h) (inputs h)

theorem orderLength : Supply.drop 1 31 order = raise 1 31 := by
  funext i
  have h : i = 0 := Fin.ext (by omega)
  subst i
  rfl

theorem restoreOrder : Proof [] (.imp (hide 1 31 complete) dataAtLength) := by
  apply Supply.eliminate 1 31 complete dataAtLength
  apply Proof.intro
  have h := Supply.introduce 1 31 coordinates order (filled (Proof.here complete []))
  rw [orderLength] at h
  exact h

def reducedAtLength := hide 1 21 requirements
def reduced : Form 0 := .imp ltSentence (.all reducedAtLength)

theorem atLength : Proof [] (.imp reducedAtLength dataAtLength) :=
  (Supply.hideImp 1 21 (p := requirements) (q := hide 22 10 complete) takeBoth).chain restoreOrder

theorem toData : PA (.imp reduced dataSentence) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  have h := ((Proof.here reduced []).more ltSentence).mp (.here _ _)
  exact atLength.closed.mp h.fresh

theorem toTrial : PA (.imp reduced Supply.supply) := toData.chain Supply.packTrial
theorem toWindow : PA (.imp reduced Supply.supply3) := toData.chain Supply.packWindow
theorem toTriple : PA (.imp reduced Supply.supply5) := toData.chain Supply.packTriple

end LTF.D.Internal.Coordinates
