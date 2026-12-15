import LTF.DESCENT.DigitPiece
import LTF.TOPJOIN.Transfer
import LTF.TOPJOIN.Reservation

namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot Written Input inputAt
  inputPoint inputDef motion afterStep readSlot addressLeft addressRight eqRead memRead)
open Trial (address E R Scored kept fresh)
open Names (Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {hd : lt d H} {a q tag sub U V Z W : M}

/-- Record the three coordinates of a graph member at separate events.
Each event comes strictly after the original membership query. -/
def event (tag a sub : M) := pair sub (address 1 a (graphSlot tag))

def record (tag a sub : M) := probeSlot (event tag a sub)

def Pick (sub x y z m : M) :=
  (sub = num 0 ∧ m = x) ∨ (sub = num 1 ∧ m = y) ∨ (sub = num 2 ∧ m = z)

def Data (g : Graded P raw rank s) (p : Env.Finite P b) (u a tag x y z : M) :=
  Act tag x y z ∧ Ok s u (beta x) ∧ Ok s u (beta y) ∧ Ok s u (beta z) ∧
  ∃ r t, Graph.Ordered g p u (beta x) (beta y) r ∧ Graph.Ordered g p u r (beta z) t ∧
    Full p raw u a t

theorem Data.later (h : Data g p u a tag x y z) (l : le u v) (sm : lt v s) :
    Data g p v a tag x y z := by
  obtain ⟨t,i,j,k,r,b,⟨c,e,h₁,h₂,h₃⟩,⟨m,n,h₄,h₅,h₆⟩,f⟩ := h
  exact ⟨t,⟨sm,i.2.mono l l⟩,⟨sm,j.2.mono l l⟩,⟨sm,k.2.mono l l⟩,r,b,
    ⟨c,e,h₁.raise l sm,h₂.raise l sm,h₃.raise l sm⟩,
    ⟨m,n,h₄.raise l sm,h₅.raise l sm,h₆.raise l sm⟩,Full.raise g f l sm⟩

theorem Data.move (t : Data g p u a tag x y z) (pos : lt (num 0) h)
    (base : le h u) (row : Row T h j) (sm : lt (T.action j u) s) :
    Data g p (T.action j u) (P.push j a) tag x y z := by
  obtain ⟨t,i,k,b,r,n,m,e,f⟩ := t
  have l := T.act_ge (le_of_lt i.1) j
  have r₁ := m.move row sm
  have r₂ := e.move row sm
  rw [betaAnchor g pos x base i row sm,betaAnchor g pos y base k row sm] at r₁
  rw [betaAnchor g pos z base b row sm] at r₂
  exact ⟨t,⟨sm,i.2.mono l l⟩,⟨sm,k.2.mono l l⟩,⟨sm,b.2.mono l l⟩,_,_,r₁,r₂,
    Full.act g f row sm⟩

theorem Pin.data {K : Kit L g p} (h : Pin K w) (tg : le tag (num 2))
    (a : SlotAt w (graphSlot tag) V) (mem : presentIn p raw (w.point.col (num 0)) U V) :
    ∃ x y z, Data g p (w.point.col (num 0)) U tag x y z := by
  obtain ⟨b,⟨x,y,z,r,t,i,j,k,⟨c,e,h₁,h₂,h₃⟩,⟨m,n,h₄,h₅,h₆⟩⟩,f⟩ := (h.read tg a).mp mem
  have one : lt (num 1) w.point.time := lt_trans (num_lt.mpr (by decide : 1 < 3)) h.1
  have l := le_of_lt ((w.earlier one).before (zero_le _) (zero_le _))
  have sm := w.point.front.bound (zero_le _)
  exact ⟨x,y,z,t,⟨sm,i.2.mono l l⟩,⟨sm,j.2.mono l l⟩,⟨sm,k.2.mono l l⟩,r,b,
    ⟨c,e,h₁.raise l sm,h₂.raise l sm,h₃.raise l sm⟩,
    ⟨m,n,h₄.raise l sm,h₅.raise l sm,h₆.raise l sm⟩,f⟩

theorem eventInj {a' tag' sub' : M} (e : event tag a sub = event tag' a' sub') :
    tag = tag' ∧ a = a' ∧ sub = sub' := by
  obtain ⟨s,f⟩ := pair_inj e
  obtain ⟨r,t⟩ := pair_inj (pair_inj f).2
  exact ⟨add_left_cancel (pair_inj (pair_inj t).1).1,r,s⟩

theorem eventHigh (tag a sub : M) : lt (address 1 a (graphSlot tag)) (event tag a sub) :=
  snd_lt_pair ..

#print axioms Pin.data

end LTF.DESCENT.Digit
