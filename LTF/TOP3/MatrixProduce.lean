import LTF.TOP3.MatrixAppend

/-! Constructing the table does not require a time interval.
Only its syntactic rank and the original height of the trial occur
in the bound. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


theorem smaller (l : lt c d) :
    le (Rank.yes c) (S (S (Syntax.peak d))) ∧ le (Rank.no c) (S (S (Syntax.peak d))) := by
  have p := lt_trans l (Syntax.peakBound d)
  have h : le (Syntax.pos c) (S (Syntax.peak d)) := by
    apply Syntax.posLow
    rwa [succ_add,add_succ]
  exact ⟨le_trans (Rank.upper c).1 (Wire.succMono h),
    le_trans (Rank.upper c).2 (Wire.succMono (le_trans (Syntax.negPos c) h))⟩

theorem area (L : Series T h H l) (p : Env.Finite P b) (K R i : M) :
    ∃ B, ∀ j, le j i → Fits L P K R B j := by
  obtain ⟨w,g⟩ := Stack.bound K i
  refine ⟨pair (num 2) (pair w (radius l s b)),?_⟩
  intro j m x z e t
  have a := pair_lt_pair (g _ m _ e) (t.low p)
  have one : lt (num 1 : M) (num 2) := by rw [numeral 1]; exact lt_succ_self _
  exact ⟨pair_lt_pair zero_lt_two a,pair_lt_pair one a⟩

theorem make (D : Access L e atom) (p : Env.Finite P b)
    (a : Leaves L P atom K R d) (hi : le (add R (S (S (Syntax.peak d)))) H) :
    ∃ B v, Lines L e atom K R B v d := by
  obtain ⟨B,fit⟩ := area L p K R (S (S (Syntax.peak d)))
  let Q (n : M) := le n d → ∃ v, Lines L e atom K R B v n
  have q : Definable Q := by
    unfold Definable Q le
    exact dp_imp (dp_or (dp_lt (dt_var 0) (dt_const d)) (dp_eq (dt_var 0) (dt_const d)))
      (dp_ex (app₂ (D.linesDef K R B) (dt_var 0) (dt_var 1)))
  suffices h : Q d from ⟨B,h (le_refl _)⟩
  apply induction_on d q
  · exact fun _ => ⟨num 0,fun c l => (not_lt_zero _ l).elim⟩
  intro n ih l
  have f := lt_of_lt_of_le (lt_succ_self _) l
  obtain ⟨v,t⟩ := ih (le_of_lt f)
  have k := smaller f
  exact append D t ⟨le_trans (add_le_add_left k.1 R) hi,
    le_trans (add_le_add_left k.2 R) hi⟩ (a n f) (fit _ k.1) (fit _ k.2)

#print axioms make
end LTF.TOP3.Command.Age.Matrix
