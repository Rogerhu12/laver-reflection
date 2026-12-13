import LTF.D.BindMany

/-! Allocate only the head and cap of each source column, then
recover the five other readings per cell beneath the two binders. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (Fields hide raise column)

variable {n : Nat}

def bandInput (w : Window n) (u : Band n) : Form n :=
  .and (.lt u.p u.markTop) (.and (.lt u.markTop u.a)
    (.and (column w.H w.s u.U) (.and (readF w.s u.U (num 0) u.a)
      (.and (readF w.s u.U w.H u.cap) (witnessesF w.H w.s w.M u.a u.U w.T)))))

def initial (w : Window n) : Form n :=
  .and (.lt (num 5) w.H) (.and w.separated
    (.and (bandInput w w.left) (.and (bandInput w w.right)
      (.and w.jump (.and (readF w.s w.T (num 0) w.t) (.lt w.t w.s))))))

/-- Slots 0..4 and 5..9 each give cap, head, block, mark top and mark.
Slots 10..21 give P, base, previous, t, T, M, s, H, B, X, H-1 and k.
Unused fields do not occur in facts or initial. -/
def compact : Fields 22 :=
  ⟨⟨var 17,var 16,var 15,var 14,var 13,var 12,var 11,var 10,
    ⟨var 9,var 8,var 7,var 6,num 0,num 0,num 0,num 0,num 0,var 5⟩,
    ⟨var 4,var 3,var 2,var 1,num 0,num 0,num 0,num 0,num 0,var 0⟩⟩,
    var 18,var 19,var 20,num 0,var 21⟩

def requirements : Form 22 := .and compact.facts (initial compact.w)

def leftSlots : Laver.Arith.Sub 5 22 := fun i =>
  if i.val = 0 then var 5 else if i.val = 1 then var 6 else if i.val = 2 then var 7
    else if i.val = 3 then var 16 else var 17

def rightSlots : Laver.Arith.Sub 5 27 := fun i =>
  if i.val = 0 then var 5 else if i.val = 1 then var 6 else if i.val = 2 then var 7
    else if i.val = 3 then var 21 else var 22

def leftReadings : Form 27 := result.sub leftSlots.up.up.up.up.up
def rightReadings : Form 32 := result.sub rightSlots.up.up.up.up.up

def half : Form 27 := .and (requirements.sub (raise 22 5)) leftReadings
def complete : Form 32 := .and (half.sub (raise 27 5)) rightReadings

theorem firstInput : Proof [] (.imp requirements (start.sub leftSlots)) := by
  have h := (Proof.here requirements []).snd
  have c := h.snd.snd.fst.snd.snd
  exact .intro (.pair (.pair h.fst (.pair c.fst c.snd.snd.fst)) c.snd.fst)

theorem secondInput : Proof [] (.imp half (start.sub rightSlots)) := by
  have h := (Proof.here half []).fst.snd
  have c := h.snd.snd.snd.fst.snd.snd
  exact .intro (.pair (.pair h.fst (.pair c.fst c.snd.snd.fst)) c.snd.fst)

theorem takeLeft : Proof [] (.imp requirements (hide 22 5 half)) := by
  have k : Proof [] (.imp (start.sub leftSlots) (hide 22 5 leftReadings)) :=
    Supply.instantiate extract leftSlots
  exact keep 22 5 requirements leftReadings (firstInput.chain k)

theorem takeRight : Proof [] (.imp half (hide 27 5 complete)) := by
  have k : Proof [] (.imp (start.sub rightSlots) (hide 27 5 rightReadings)) :=
    Supply.instantiate extract rightSlots
  exact keep 27 5 half rightReadings (secondInput.chain k)

theorem takeBoth : Proof [] (.imp requirements (hide 22 10 complete)) :=
  takeLeft.chain (Supply.hideImp 22 5 (p := half) (q := hide 27 5 complete) takeRight)

end LTF.D.Internal.Coordinates
