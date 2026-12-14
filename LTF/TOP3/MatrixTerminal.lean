import LTF.TOP3.MatrixOrdinary
import LTF.TOP3.MatrixNonlogical

/-! Keep both readings of the terminal alternative on the same
table. The positive one starts at a common extension of the chosen
zero assignment and comes with the full proof interval. -/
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


open Syntax (payment)
variable {q : M}

def Terminal (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (d q : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧ Lines L (Env.edit p d) (atomAt L raw U d b)
      (limit d) (ceiling d) B v d ∧
      (StillOpen L p d B v ∨ (LostOutput L p d B v q ∧ PositiveOutput L p d B v q))

theorem selectedTerminal {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧ Rejected q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧
      le (add (ceiling (σ 5)) (S (S (peak (σ 5))))) (S (σ 4)) ∧
    ∃ b : M, ∃ P : Slots (actual η ok) (S (η 21)) M,
    ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank (η 26),
      Terminal c.toChain.series (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) (σ 5) q := by
  obtain ⟨q,h,t,η,ok,old,cnt,c,pos,b,P,r,z,p,g,⟨J,U,B,v,book,lines⟩,run⟩ := selected sel
  have high : lt (add (σ 5) (num 323)) (S (σ 4)) := by
    have eq : σ 4 = add (add (σ 5) (num 323)) (add (σ 7) (σ 6)) :=
      soundCtx H6.Pieces.count σ sel
    rw [eq]
    exact lt_succ.mpr (le_add_right ..)
  have hi := height t (Syntax.selectedPeak sel) high
  have realHi := le_trans hi (actualHeight ok cnt)
  have hp := lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 9)) (Syntax.selectedPeak sel)
  refine ⟨q,h,t,fromSource (selectedHost σ sel) h,η,ok,old,cnt,c,pos,hi,
    b,P,r,z,p,g,J,U,B,v,book,lines,?_⟩
  have lost := lostNonlogical c.toChain book lines realHi (High.excludesLiterals σ sel)
  rcases positiveOrOrigin c.toChain (Heredity.Expiry.finite g p) book lines realHi hp t run with o|yes
  · exact .inl (lost o)
  rcases dispute c.toChain (Heredity.Expiry.finite g p) book lines realHi t run with o|no
  · exact .inl (lost o)
  exact .inr ⟨no,yes⟩

#print axioms selectedTerminal
end LTF.TOP3.Command.Age.Matrix
