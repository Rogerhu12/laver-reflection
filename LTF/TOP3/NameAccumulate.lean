import LTF.TOP3.NameValidation

/-! A single arithmetic operation makes its whole numerical range
available at the next column. Two doubletons and their containing
graph then fit in three further columns. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)

theorem delayFour (a b c : M) : le (num 4) (conj a (conj b c)) := by
  rw [numeral 3,numeral 2,numeral 1,numeral 0]
  have s := le_trans (upLe (upLe (zero_le _))) (conjCost b c)
  exact le_trans (upLe (upLe (le_trans s (le_add_left a _)))) (conjCost ..)

private theorem growthFour (e : (frame L p d).Step (num 4) w y') :
    le (S (S (S (S (w.col (num 0)))))) (y'.col (num 0)) := by
  obtain ⟨u,j,k⟩ := Frame.parts (i := 1) (j := 3) e
  obtain ⟨v,l,m⟩ := Frame.parts (i := 1) (j := 2) k
  obtain ⟨z,a,b⟩ := Frame.parts (i := 1) (j := 1) m
  have s := le_trans (upLe (later j)) (later l)
  exact le_trans (upLe (le_trans (upLe s) (later a))) (later b)

variable {B₀ : Binary} {N : Ternary} {hd : lt d H}

theorem Recipe.construct (rule : Recipe L p v hd B₀ N x F)
    (a : Load w i (beta x)) (b : Load w j (beta k))
    (e : (frame L p d).Step n w y') (low : le (num 4) n) :
    ∃ c, Ok s (y'.col (num 0)) c ∧ TableOf F k c := by
  let r := w.col (num 0)
  have ready : ∀ i, le i k → Depth (S r) (S r) (beta (F i)) := by
    intro i l
    have u := b.ok.2.ordBound
    have q := fits_iff.mpr (lt_of_le_of_lt l (fits_iff.mp u.2))
    exact ordFits _ (zero_lt_succ _) (rule.fits a.ok.2.ordBound.2 q)
  obtain ⟨c,t,g⟩ := buildTable rule.dp b.ok.2.next ready
  obtain ⟨y,j,_,l⟩ := Frame.cut e low
  have h := le_trans (growthFour j) (heightLe l)
  exact ⟨c,⟨y'.front.bound (zero_le _),t.mono h h⟩,g⟩

#print axioms Recipe.construct
end LTF.TOP3.Command.Names.Recursion
