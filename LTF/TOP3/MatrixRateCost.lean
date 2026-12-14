import LTF.TOP3.MatrixInterval
import LTF.TOP3.SyntaxCompress

/-! The proof induction uses only rows below d. Higher cells are
outside the equations of the sign table and need no coherence law. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

variable {p : Env.Finite P b} {raw : M → M → M → Prop}

def RateCost (L : Series T h H l) (p : Env.Finite P b) (K j d B v n c : M) :=
  lt c d ∧ Cost L p K j d B v n c

theorem rateCostDef (C : Chain T h H l X) (p : Env.Finite P b)
    (lines : Lines C.series (Env.edit p d) atom K R B v d)
    (hi : le (add R (S (S (Syntax.peak d)))) H) (j : M) :
    Definable₂ (RateCost C.series p K j d B v) := by
  have eq : RateCost C.series p K j d B v =
      fun n c => lt c d ∧ Interval C.series (Env.slots p d) K j B v n c := by
    funext n c
    apply propext
    apply and_congr_right
    intro h
    exact intervalAt (lines c h).2.1 (wideOf hi h).2
  rw [eq]
  unfold Definable₂
  apply dp_and
  · apply dp_lt
    · apply dt_var
    exact dt_const d
  exact intervalDef C (Env.liftFinite p d) K j B v

theorem rateWeaken (q : RateCost L p K j d B v n c) (h : le n m) :
    RateCost L p K j d B v m c := by
  refine ⟨q.1,?_⟩
  intro w z step bad
  obtain ⟨u,path,_⟩ := (Space L (Env.slots p d) K j).cut step h
  exact q.2 w u path bad

theorem rateReuse (C : Chain T h H l X) (p : Env.Finite P b)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b) K R B v d)
    (hi : le (add R (S (S (Syntax.peak d)))) H) (j : M) :
    Syntax.Reuse (add (Syntax.peak d) (Syntax.peak d)) d (RateCost C.series p K j d B v) := by
  intro n u a t q i hit ok hit' ok' ca cq yes
  exact ⟨lt_of_lt_of_le (Wire.checkedLow ok') (Wire.segmentLe hit'),
    reuse C p lines hi hit ok hit' ok' ca cq yes.2⟩

#print axioms rateCostDef
#print axioms rateReuse
end LTF.TOP3.Command.Age.Matrix
