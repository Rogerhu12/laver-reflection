import LTF.DESCENT.ProbeRead
import LTF.DESCENT.DigitForward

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

/-- Any element of the stored graph is compared with the ordinary
operation request on the two coordinates just read. -/
def Back (k : M) (F : M → Prop) :=
  ∀ tag a i j p r q, le tag (num 2) →
    i = record tag a (num 0) → j = record tag a (num 1) →
    p = ordered i j → r = witness (op tag i j) → q = ordered p r →
    lt (address 1 a (graphSlot tag)) k → lt (address 1 i block) k →
    lt (address 1 j block) k → lt (address 0 a q) k → R F a (graphSlot tag) →
      R F i block ∧ R F j block ∧ E F a q

private theorem dtOrder {N : Nat} {a b : (Fin N → M) → M}
    (p : DT a) (q : DT b) : DT (fun e => ordered (a e) (b e)) := by
  unfold ordered couple doubleSlot
  repeat' first
    | exact p
    | exact q
    | apply dt_pair
    | apply dt_const

theorem backDef : Definable₂ (fun k u : M => Back k (bit u)) := by
  unfold Definable₂ Back R E record probeSlot event address graphSlot witness op le
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_and
    | apply dp_imp
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dtOrder
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem back (sc : Scored c g p v hd k n u w₁.point w₂.point w₃.point)
    (init : Initial w₂) (pay : ∀ i, lt i k → Paid (requests M) pos i w₂)
    (ds : ∀ i, lt i k → Doubled i w₂) (done : ∀ i, lt i k → Probed v hd i w₂) :
    Back k (bit u) := by
  rintro tag a i j m r q tg rfl rfl rfl rfl rfl _ l h t e
  obtain ⟨U,x,y,z,o,f,b,c⟩ := coordinates sc done tg (lt_trans addressLeft l)
    (lt_trans addressLeft h) e
  refine ⟨(readBlock sc init l).mpr ⟨x,b⟩,(readBlock sc init h).mpr ⟨y,c⟩,?_⟩
  have ready := lt_trans addressRight t
  have low := lt_trans (snd_lt_pair ..) (lt_trans (orderedRight ..) ready)
  have out := paidOp (pay _ low) b c f.1
  obtain ⟨V,w,p⟩ := matchGraph f b c out ds ready
  exact (eqRead sc t o w).mpr p

theorem tracedBack {F : M → Prop} (h : TOP2.Branch.Traced F Back)
    (tg : le tag (num 2)) (r : R F a (graphSlot tag)) :
    ∃ i j, R F i block ∧ R F j block ∧
      E F a (ordered (ordered i j) (witness (op tag i j))) := by
  let i := record tag a (num 0)
  let j := record tag a (num 1)
  let q := ordered (ordered i j) (witness (op tag i j))
  let a₀ := address 1 a (graphSlot tag)
  let a₁ := address 1 i block
  let a₂ := address 1 j block
  let a₃ := address 0 a q
  let N := pair (pair a₀ a₁) (pair a₂ a₃)
  have l₀ : lt a₀ N := lt_trans (fst_lt_pair ..) (fst_lt_pair ..)
  have l₁ : lt a₁ N := lt_trans (snd_lt_pair ..) (fst_lt_pair ..)
  have l₂ : lt a₂ N := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have l₃ : lt a₃ N := lt_trans (snd_lt_pair ..) (snd_lt_pair ..)
  obtain ⟨k,U,b,obs,agree⟩ := h N
  obtain ⟨u,v,w⟩ := obs tag a i j _ _ q tg rfl rfl rfl rfl rfl (lt_trans l₀ b)
    (lt_trans l₁ b) (lt_trans l₂ b) (lt_trans l₃ b) ((agree _ l₀).mp r)
  exact ⟨i,j,(agree _ l₁).mpr u,(agree _ l₂).mpr v,(agree _ l₃).mpr w⟩

#print axioms backDef
#print axioms tracedBack

end LTF.DESCENT.Digit
