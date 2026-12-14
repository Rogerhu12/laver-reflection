import LTF.TOP3.FullSeparation
import LTF.TOP3.FullScheme

/-! A single quantified universe and a single table pay for both
branches of the original schemes, before choosing an occurrence
or an internal matrix. -/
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

theorem separationPaid (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 2) d)
    (low : lt q d) (ok : Runs (scheme 7 sepA) (pair i q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (Wire.price q (one 7 i)) q := by
  have cost : le q (Wire.price q (one 7 i)) :=
    le_trans (le_of_lt (lt_trans (fst_lt_pair q (pair (one 0 (one 7 i)) (num 0)))
      (lt_two_pow_self _))) (le_mul_of_pos_right _ (zero_lt_succ _))
  obtain ⟨a,w,rfl⟩ := sepChecked ok
  have base : lt (request a) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (request a)
        (request a) := by
    intro l z v' step bad
    exact Closes.weaken (fullSeparation tbl logic mark w l) (quantPrice _ _) step bad
  intro z v' step bad
  exact Closes.weaken (logic.closeCover _ low base) cost step bad

theorem bothPrograms (c : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt d H) (mark : le (num 2) d) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : Tri M, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s, ∃ v : M,
      Certified c g p v d ∧ Legal c g p v hi ∧
      (∀ q o, Wire.Occurs d q (one 7 o) → Checked (singleton q (one 7 o)) q →
        Runs (scheme 7 sepA) (pair o q) (num 1) →
        LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
          (Wire.price q (one 7 o)) q) ∧
      (∀ q o, Wire.Occurs d q (one 7 o) → Checked (singleton q (one 7 o)) q →
        Runs (scheme 8 replA) (pair o q) (num 1) →
        LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
          (Wire.price q (one 7 o)) q) := by
  obtain ⟨b,P,raw,rank,p,g,v,tbl,logic,paid⟩ := replacements c pos hi mark
  refine ⟨b,P,raw,rank,p,g,v,tbl,logic,?_,paid⟩
  intro q o hit checked run z v' e r
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  exact separationPaid tbl logic mark low run e r

#print axioms bothPrograms
end LTF.TOP3.Command.Heredity.Expiry