import LTF.TOP3.MatrixNonlogical

/-! The final alternative is about the one comparison book and
the two signs of a single matrix on the actual selected trial. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


open Laver.Arith
open LTF.I.References (Checked)
open Syntax (limit)
open Heredity (Graded)

def Focus (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (d q : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧ Lines L (edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
      (StillOpen L p d B v ∨ LostOutput L p d B v q)

theorem selectedFocus {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧
      le (add (ceiling (σ 5)) (S (S (peak (σ 5))))) (S (σ 4)) ∧
    ∃ b : M, ∃ P : Slots (actual η ok) (S (η 21)) M,
    ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank (η 26),
      Focus c.toChain.series (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) (σ 5) q := by
  obtain ⟨q,h,t,η,ok,old,cnt,c,pos,hi,b,P,r,z,p,g,J,U,B,v,book,lines,dispute⟩ :=
    selectedDispute sel
  refine ⟨q,h,t,η,ok,old,cnt,c,pos,hi,b,P,r,z,p,g,J,U,B,v,book,lines,?_⟩
  rcases dispute with r|r
  · exact .inl (lostNonlogical c.toChain book lines
      (le_trans hi (actualHeight ok cnt)) (High.excludesLiterals σ sel) r)
  exact .inr r

#print axioms selectedFocus
end LTF.TOP3.Command.Age.Matrix