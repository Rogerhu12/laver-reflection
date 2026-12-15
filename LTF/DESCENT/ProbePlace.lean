import LTF.DESCENT.ProbeDef
import LTF.DESCENT.DigitExtra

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

variable {w₁ w₂ w₃ : Site c.series (finite g p) d} {K : Kit c.series g p}

private theorem choosePart (r : Data g p u a tag x y z) (sb : le sub (num 2)) :
    ∃ m, Pick sub x y z m ∧ Ok s u (beta m) := by
  rcases tagCases sb with rfl|rfl|rfl
  · exact ⟨_,.inl ⟨rfl,rfl⟩,r.2.1⟩
  · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩),r.2.2.1⟩
  exact ⟨_,.inr (.inr ⟨rfl,rfl⟩),r.2.2.2.1⟩

private theorem recordPart (low : lt (event tag a sub) k) (width : le (pair (num 20) k) d)
    (sb : le sub (num 2)) (l : SlotAt w a U)
    (r : Data g p (w.point.col (num 0)) U tag x y z) :
    ∃ o, Pinned.alter (Env.edit (finite g p) d) (record tag a sub) w o ∧
      Marked (event tag a sub) a tag sub o := by
  obtain ⟨m,q,f⟩ := choosePart r sb
  have b := probeTag (event tag a sub)
  have ne := distinct (lt_trans addressLeft (lt_trans (eventHigh tag a sub) (auxWide b)))
  obtain ⟨o,e,atM⟩ := TOPJOIN.putSlot w (auxRoom width low b) (oldPresent g p f)
  refine ⟨o,e,U,x,y,z,m,l.other e ne,?_,q,?_⟩
  · rw [← e.2.2.1]
    exact r
  have ok : Ok s (o.point.col (num 0)) (beta m) := by rw [← e.2.2.1]; exact f
  exact Alias.atSlot g ok atM

theorem inspect (tbl : Certified c g p v d) (hd : lt d H)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d)
    (lo : lt i k) (pin : Pin K w₁) (all : kept (verdict c g p v hd) i w₁.point) :
    ∃ o, (w₁ = o ∨ Pinned.alter (Env.edit (finite g p) d) (probeSlot i) w₁ o) ∧
      Probed v hd i o := by
  by_cases b : ∃ tag a sub, i = event tag a sub ∧ le tag (num 2) ∧ le sub (num 2)
  · obtain ⟨tag,a,sub,rfl,tg,sb⟩ := b
    rcases decideMembership tbl hd (eventHigh tag a sub) lo room all with miss|⟨U,V,l,t,r⟩
    · refine ⟨w₁,.inl rfl,?_⟩
      intro tag' a' sub' eq _ _
      obtain ⟨rfl,rfl,rfl⟩ := eventInj eq
      exact .inl miss
    obtain ⟨x,y,z,h⟩ := pin.data tg t r
    obtain ⟨o,e,q⟩ := recordPart lo width sb l h
    refine ⟨o,.inr e,?_⟩
    intro tag' a' sub' eq _ _
    obtain ⟨rfl,rfl,rfl⟩ := eventInj eq
    exact .inr q
  exact ⟨w₁,.inl rfl,fun t a s e f g => (b ⟨t,a,s,e,f,g⟩).elim⟩

noncomputable def probe (K : Kit c.series g p) (tbl : Certified c g p v d) (hd : lt d H)
    (pos : lt (num 0) h) (room : le (fresh k) d) (width : le (pair (num 20) k) d) :
    Piece K d k v hd where
  post := inspection c g p pos v hd
  postDef := inspectionDef tbl hd pos room
  postKeep := fun {i _ _} l m t => inspectionKeep c g p pos v hd room (lt_trans l m)
    (le_trans (le_of_lt l) (anyHigh t)) (auxEarlier (probeTag i) t l)
  postFresh := fun {i} l => inspectionKeep c g p pos v hd room l
    (le_of_lt (Trial.freshAbove _)) (auxFresh (probeTag i))
  postAux := fun l t ne => inspectionKeep c g p pos v hd room l (le_of_lt (auxWide t)) ne.symm
  place := fun l pin _ all => inspect tbl hd room width l pin all

#print axioms probe

end LTF.DESCENT.Digit
