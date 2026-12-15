import LTF.DESCENT.ProbeBack
import LTF.DESCENT.SampleBuild
import LTF.DESCENT.SampleDef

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

/-- Both predicates are taken from the same scored point. Only the
numerical realizations inside Q may vary with the finite cutoff. -/
def Observations (k : M) (V F : M → Prop) :=
  Forward k V ∧ Back k V ∧ Readout.Q k V F

theorem observationsDef :
    Definable₄ (fun k v f (_ : M) => Observations k (bit v) (bit f)) :=
  dp_and (app₂ forwardDef (dt_var 0) (dt_var 1))
    (dp_and (app₂ backDef (dt_var 0) (dt_var 1)) Readout.qDef)

theorem charge (c : Chain T h H l X) (g : Graded P raw rank s) (p : Env.Finite P b)
    (tbl : Certified c g p v d) (hd : lt d H) (base : lt (num 1) h)
    (length : lt (num 3) l) (positive : lt (num 0) k)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) :
    ∃ A : TOPJOIN.Extra c.series (finite g p) d k v hd,
      ∀ {n u} {w o last : Site c.series (finite g p) d},
        Scored c g p v hd k n u w.point o.point last.point →
        A.init o → (∀ i, lt i k → A.post i o) →
        ∃ f, Observations k (bit u) (bit f) := by
  have pos := lt_trans zero_lt_one base
  have high := tall width hd
  have hr := height high
  let K := kit c.series g p pos length hr
  let Q := probe K tbl hd pos room width
  refine ⟨extra c g p base positive width hd Q,?_⟩
  intro n u w o last sc init tasks
  have a : LTF.RULES.LongTrial.Number.Initial o := init.1
  have b : Pin K o := init.2
  have h (i : M) (l : lt i k) : stamp c.series g p d pos hr i o := (tasks i l).1
  have paid (i : M) (l : lt i k) : Paid (requests M) pos i o := (h i l).1
  obtain ⟨f,m⟩ := Readout.sampled sc a paid
  exact ⟨f,forward sc b a high h,
    back (w₁ := w) (w₂ := o) (w₃ := last) sc a paid (fun i l => (h i l).2.1) (fun i l => (tasks i l).2),m⟩

#print axioms observationsDef
#print axioms charge

end LTF.DESCENT.Digit
