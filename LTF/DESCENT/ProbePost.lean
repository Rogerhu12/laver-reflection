import LTF.DESCENT.ProbeData
import LTF.TOPJOIN.Absence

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

def Marked (i a tag sub : M) (w : Site L (finite g p) d) :=
  ∃ U x y z m, SlotAt w a U ∧ Data g p (w.point.col (num 0)) U tag x y z ∧
    Pick sub x y z m ∧ At w (probeSlot i) m

def Probed (v : M) (hd : lt d H) (i : M) (w : Site c.series (finite g p) d) :=
  ∀ tag a sub, i = event tag a sub → le tag (num 2) → le sub (num 2) →
    TOPJOIN.Absent v hd a (graphSlot tag) w ∨ Marked i a tag sub w

noncomputable def inspection (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (v : M) (hd : lt d H) (i : M) :
    Test (fieldFrame c.series (finite g p) d) where
  holds := Probed v hd i
  stable := by
    intro n w o e t tag a sub eq tg sb
    rcases t tag a sub eq tg sb with r|⟨U,x,y,z,m,j,l,q,f⟩
    · exact .inl (r.later e)
    exact .inr ⟨U,x,y,z,m,j.later e,l.later (afterStep e) (o.point.front.bound (zero_le _)),
      q,(input g p pos c.series d _ m).stable e f⟩
  cov := by
    intro w o e t tag a sub eq tg sb
    rcases t tag a sub eq tg sb with r|⟨U,x,y,z,m,j,l,q,f⟩
    · exact .inl (r.move e)
    obtain ⟨r,s⟩ := motion e
    refine .inr ⟨_,x,y,z,m,s.carry j,?_,q,(input g p pos c.series d _ m).cov e f⟩
    rw [s.head]
    exact l.move pos w.point.front.start s.row s.lim

theorem probeTag (i : M) : AuxSlot i (probeSlot i) := .inr (.inr (.inr rfl))

theorem inspectionKeep (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (v : M) (hd : lt d H)
    (room : le (fresh k) d) (low : lt i k) (small : le i j) (ne : probeSlot i ≠ j) :
    Keeps (inspection c g p pos v hd i) j := by
  intro w o e t tag a sub eq tg sb
  have m : lt (address 1 a (graphSlot tag)) i := eq.symm ▸ eventHigh tag a sub
  have b := lt_of_lt_of_le m small
  rcases t tag a sub eq tg sb with r|⟨U,x,y,z,n,l,r,q,f⟩
  · exact .inl (r.keep (lt_trans m low) room b e)
  refine .inr ⟨U,x,y,z,n,l.other e (distinct (lt_trans addressLeft b)),?_,q,At.keeps _ ne e f⟩
  rw [← e.2.2.1]
  exact r

theorem decideMembership (tbl : Certified c g p v d) (hd : lt d H)
    (bound : lt (address 1 i j) a) (lo : lt a k) (room : le (fresh k) d)
    (all : kept (verdict c g p v hd) a w₁.point) :
    TOPJOIN.Absent v hd i j w₁ ∨ ∃ x y, SlotAt w₁ i x ∧ SlotAt w₁ j y ∧
      presentIn p raw (w₁.point.col (num 0)) x y := by
  have ready : lt (pair (Code.member (num 0) (num 1)) (pair i (pair j (num 0)))) k :=
    lt_trans bound lo
  rcases all.2 _ bound with t|t
  · right
    have low := Trial.lowCode ready room
    have fit := Trial.fitHere ready room
    have x := Trial.slotZero i j
    have y := Trial.slotOne i j
    refine ⟨_,_,Trial.labelAt w₁.point (fit _ _ x),Trial.labelAt w₁.point (fit _ _ y),?_⟩
    exact (fullMem (w := Trial.atEnv (pair i (pair j (num 0))) w₁.point) tbl hd low
      (Trial.readsLabel w₁.point (Names.lhs (j := 1) _ low) fit x)
      (Trial.readsLabel w₁.point (Names.rhs (j := 1) _ low) fit y)).1.mp (t _ _ rfl)
  rcases t with ⟨q,e,r,n,f⟩|⟨z,q,e,f,r,_⟩
  · exact .inl ⟨q,e,r,f⟩
  have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj (pair_inj r).1).1
  exact (by decide : (1 : Nat) ≠ 4) bad |>.elim

#print axioms decideMembership

end LTF.DESCENT.Digit
