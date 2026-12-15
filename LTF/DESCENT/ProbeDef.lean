import LTF.DESCENT.ProbePost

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

private def detail (g : Graded P raw rank s) (p : Env.Finite P b) (u a tag code : M) :=
  ∃ x y z, code = pair x (pair y z) ∧ Data g p u a tag x y z

private theorem detailDef (g : Graded P raw rank s) (p : Env.Finite P b) (pos : lt (num 0) h) :
    Definable₄ (detail g p) := by
  have ok : Definable₂ (Ok s) := Names.okDef T pos
  unfold Definable₄ detail Data beta H6.Names.ord
  repeat' first
    | apply app₄ (Graph.orderedDef g p)
    | apply app₄ actDef
    | apply app₂ ok
    | apply (fullDef g p).dp
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_mul
    | apply dt_var
    | apply dt_const

private def checkAt (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i a tag sub code : M) :=
  ∃ j u e U x y z m, Input c code j u e ∧ Env.At d b e a U ∧
    detail g p u U tag (pair x (pair y z)) ∧ Pick sub x y z m ∧
      Value p raw d u e (probeSlot i) m

private theorem checkDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (d : M) :
    Definable₄ (fun tag a sub code => checkAt c g p d (event tag a sub) a tag sub code) := by
  unfold Definable₄ checkAt Pick probeSlot event address graphSlot
  repeat' first
    | apply app₄ (inputDef c)
    | apply app₄ (detailDef g p pos)
    | apply app₄ (valueDef g p pos d)
    | apply Env.dpAt
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem checkIff :
    checkAt c g p d i a tag sub (TOPJOIN.code w₁) ↔ Marked i a tag sub w₁ := by
  constructor
  · rintro ⟨j,u,e,U,x,y,z,m,t,l,⟨x',y',z',q,r⟩,f,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := (inputAt w₁).mp t
    obtain ⟨rfl,w⟩ := pair_inj q
    obtain ⟨rfl,rfl⟩ := pair_inj w
    exact ⟨U,_,_,_,m,l,r,f,h⟩
  rintro ⟨U,x,y,z,m,l,r,f,h⟩
  exact ⟨_,_,_,U,x,y,z,m,inputPoint w₁,l,⟨x,y,z,rfl,r⟩,f,h⟩

theorem inspectionDef (tbl : Certified c g p v d) (hd : lt d H)
    (pos : lt (num 0) h) (room : le (fresh k) d) :
    TOPJOIN.Indexed (inspection c g p pos v hd) k := by
  let F := fun i code => ∀ tag a sub, i = event tag a sub → le tag (num 2) → le sub (num 2) →
    Trial.NegRow v d b (address 1 a (graphSlot tag)) code ∨
      checkAt c g p d (event tag a sub) a tag sub code
  refine ⟨F,?_,?_⟩
  · have ck := checkDef c g p pos d
    unfold Definable₂ F event address graphSlot le
    repeat' first
      | apply app₄ ck
      | apply app₂ (Trial.negDef v d b)
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_eq
      | apply dp_lt
      | apply dt_pair
      | apply dt_add
      | apply dt_var
      | apply dt_const
  intro i lo w
  constructor
  · rintro r tag a sub eq tg sb
    subst i
    exact (r tag a sub rfl tg sb).imp
      (Trial.negAt tbl hd room w.row w.col (lt_trans (eventHigh ..) lo)).mp checkIff.mp
  rintro r tag a sub eq tg sb
  subst i
  exact (r tag a sub rfl tg sb).imp
    (Trial.negAt tbl hd room w.row w.col (lt_trans (eventHigh ..) lo)).mpr checkIff.mpr

#print axioms inspectionDef

end LTF.DESCENT.Digit
