import LTF.TOP3.FullImage
import LTF.TOP3.SeparationOrigin

/-! Consume the checked replacement scheme and all internal
closing quantifiers, with the price of the actual singleton. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

theorem quant33 (x a : M) : le (num 33) (quant x a) := by
  have t : le (num 1) (pair x (pair a (num 0))) := by
    rw [numeral 0]
    exact succ_le_of_lt (lt_of_le_of_lt (zero_le _) (fst_lt_pair ..))
  have u := Wire.succMono (mul_le_mul_left t (num 2))
  rw [mul_one,← numeral 2] at u
  have l : le (num 33 : M) (mul (pow (num 2) (num 4)) (num 3)) := by
    rw [← num_pow,← num_mul]
    exact le_of_lt (num_lt.mpr (by decide))
  exact le_trans l (mul_le_mul_left u _)

theorem replacementPaid (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 2) d)
    (low : lt q d) (ok : Runs (scheme 8 replA) (pair i q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (Wire.price q (one 7 i)) q := by
  have cost : le q (Wire.price q (one 7 i)) :=
    le_trans (le_of_lt (lt_trans (fst_lt_pair q (pair (one 0 (one 7 i)) (num 0)))
      (lt_two_pow_self _))) (le_mul_of_pos_right _ (zero_lt_succ _))
  obtain ⟨a,w,rfl⟩ := replacementChecked ok
  have base : lt (replacement a) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (replacement a)
        (replacement a) := by
    intro l z v' step bad
    exact Closes.weaken (fullReplacement tbl logic mark w l) (quant33 _ _) step bad
  intro z v' step bad
  exact Closes.weaken (logic.closeCover _ low base) cost step bad

theorem replacements (c : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt d H) (mark : le (num 2) d) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : Tri M, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s, ∃ v : M,
      Certified c g p v d ∧ Legal c g p v hi ∧
      ∀ q o, Wire.Occurs d q (one 7 o) → Checked (singleton q (one 7 o)) q →
        Runs (scheme 8 replA) (pair o q) (num 1) →
        LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
          (Wire.price q (one 7 o)) q := by
  obtain ⟨b,P,raw,rank,p,g⟩ := LayerCode.build T pos s
  obtain ⟨v,tbl,logic⟩ := written c g p hi
  refine ⟨b,P,raw,rank,p,g,v,tbl,logic,?_⟩
  intro q o hit checked run a b e r
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  exact replacementPaid tbl logic mark low run e r

#print axioms replacementPaid
#print axioms replacements
end LTF.TOP3.Command.Heredity.Expiry