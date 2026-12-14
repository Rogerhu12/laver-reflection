import LTF.TOP3.MatrixPrice

/-! No input is added to the selected host. The negative sign
at a singleton, or the missing negative sign at the conclusion,
refers to the very book produced on the actual graded domain. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Laver.Arith
open LTF.I.References (Checked)
open LTF.TOP3.Command.Syntax (limit peak)
open Relative (Scale Look)
open Heredity (Rows Graded)
variable {raw : M → M → M → Prop}

def Hearing (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (d q : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧ Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
      (LostOrigin L p d B v ∨ LostOutput L p d B v q)

def AtIssue (L : Series T h H l) (d q : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
  ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
    Hearing L (Heredity.Expiry.finite g p) (Heredity.Expiry.restrictedRows g p)
      (Heredity.Expiry.look g p) d q

theorem atIssue (C : Chain T h H l X) (ok : Checked d c)
    (hi : le (add (ceiling d) (S (S (peak d)))) H) (data : Equipped C.series d) :
    AtIssue C.series d c := by
  obtain ⟨b,P,r,t,p,g,⟨J,U,B,v,book,lines⟩,run⟩ := data
  exact ⟨b,P,r,t,p,g,J,U,B,v,book,lines,
    dispute C (Heredity.Expiry.finite g p) book lines hi ok run⟩

theorem actualHeight {η : Fin 33 → M} {a : M}
    (ok : sat η D.Internal.Supply.slots.checked) (count : η 32 = a) : le (S a) (η 27) := by
  rw [← count]
  exact succ_le_of_lt (LTF.TOP3.Command.checked η ok).1

theorem selectedDispute {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧
      le (add (ceiling (σ 5)) (S (S (peak (σ 5))))) (S (σ 4)) ∧
      AtIssue c.toChain.series (σ 5) q := by
  obtain ⟨q,src,tape,η,ok,old,cnt,c,hi,data⟩ := selected sel
  have eq : σ 4 = add (add (σ 5) (num 323)) (add (σ 7) (σ 6)) :=
    soundCtx H6.Pieces.count σ sel
  have high : lt (add (σ 5) (num 323)) (S (σ 4)) := by
    rw [eq]
    exact lt_succ.mpr (le_add_right ..)
  have width := height tape (Syntax.selectedPeak sel) high
  exact ⟨q,src,tape,η,ok,old,cnt,c,hi,width,atIssue c.toChain tape
    (le_trans width (actualHeight ok cnt)) data⟩

#print axioms atIssue
#print axioms selectedDispute
end LTF.TOP3.Command.Age.Matrix
