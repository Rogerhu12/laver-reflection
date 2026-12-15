import LTF.TOPJOIN.Event

/-! Code both graph tests arithmetically at the original row
address. The negative cases use the very same trial signs. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}

def Receipt (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d v f i z : M) :=
  (∀ x, i = forward x → NegRow v d b (address 1 x lower) z ∨
    WiredAt c g p d f (four x (slotC i) (slotA i) (slotB i)) z) ∧
  (∀ x, i = backward x → NegRow v d b (address 1 x graph) z ∨
    WiredAt c g p d f (four (slotA i) x (slotB i) (slotC i)) z)

theorem receiptDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d v f : M) : Definable₂ (Receipt c g p d v f) := by
  have record := wiredAtDef c g p d f
  have absence := negDef v d b
  unfold Definable₂ Receipt forward backward four slotA slotB slotC address shift
  repeat' first
    | apply app₂ absence
    | apply app₂ record
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem receiptAt (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) (l : lt i k) (w : Site c.series (finite g p) d) :
    Receipt c g p d v f i (code w) ↔ GraphEvent v hi f i w := by
  have tag (x y : M) (lim : lt (address 1 x y) k) :
      NegRow v d b (address 1 x y) (code w) ↔ Absent v hi x y w :=
    negAt tbl hi room w.row w.col lim
  apply and_congr
  · apply forall_congr'
    intro x
    apply imp_congr_right
    intro h
    subst i
    exact or_congr (tag _ _ (lt_trans (forwardOld x) l)) (wiredAt_iff w)
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro h
  subst i
  exact or_congr (tag _ _ (lt_trans (backwardOld x) l)) (wiredAt_iff w)

theorem graphWritten (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) (f : M) :
    Written (GraphEvent (c := c) (g := g) (p := p) v hi f) k :=
  ⟨_,receiptDef c g p d v f,fun _ t w => receiptAt tbl hi room t w⟩

#print axioms graphWritten
end LTF.TOPJOIN
