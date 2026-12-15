import LTF.TOP3.SeparationOpen
import LTF.TOP3.SeparationBind
import LTF.TOP3.CommandZF

/-! The raw separation branch of an actual checked singleton.
This is validity in the mixed domain with literal equality. It
makes no extensionality claim about that equality. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker LTF.B.HeadCheck LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run LTF.B.Raw.ZACode
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d q o v c : M}
  {T : Table s t} {u : Chain T h H l X} {pos : lt (num 0) h}

theorem requested (c : M) : eval sepA c = request c := by
  simp only [sepA,exA,iffA,andA,allEval,negEval,impEval,memEval,atAdd,atLit,atId] <;> rfl

theorem sepChecked (ok : Runs (scheme 7 sepA) (pair o q) (num 1)) :
    ∃ c, WF c ∧ q = eval closeA (request c) := by
  obtain ⟨a,w,e⟩ := schemeBody ok
  rw [requested] at e
  exact ⟨_,w,e⟩

theorem paid (hi : lt d H) (mark : le (num 2) d)
    (g : TableOK u pos v d)
    (logic : Logic d (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
      (CheckAt u.series (bounded T pos) v hi) (Env.edit (bounded T pos) d).under)
    (low : lt q d) (ok : Runs (scheme 7 sepA) (pair o q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
      (CheckAt u.series (bounded T pos) v hi) (Wire.price q (one 7 o)) q := by
  have cost : le q (Wire.price q (one 7 o)) :=
    le_trans (le_of_lt (lt_trans (fst_lt_pair q (pair (one 0 (one 7 o)) (num 0)))
      (lt_two_pow_self _))) (le_mul_of_pos_right _ (zero_lt_succ _))
  obtain ⟨c,w,rfl⟩ := sepChecked ok
  have base : lt (request c) d →
      LTF.TOP3.Command.Valid (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
        (CheckAt u.series (bounded T pos) v hi) (request c) (request c) := by
    intro l a b step bad
    exact Closes.weaken (openSep g hi mark logic w l) (quantPrice _ _) step bad
  intro a b step bad
  exact Closes.weaken (logic.closeCover _ low base) cost step bad

theorem separation (u : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt d H) (mark : le (num 2) d) :
    ∃ v, TableOK u pos v d ∧
    Logic d (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
      (CheckAt u.series (bounded T pos) v hi) (Env.edit (bounded T pos) d).under ∧
    ∀ q o, Wire.Occurs d q (one 7 o) → Checked (singleton q (one 7 o)) q →
      Runs (scheme 7 sepA) (pair o q) (num 1) →
      LTF.TOP3.Command.Valid (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
        (CheckAt u.series (bounded T pos) v hi) (Wire.price q (one 7 o)) q := by
  obtain ⟨v,g,f,_⟩ := provide u pos hi mark
  refine ⟨v,g,f,?_⟩
  intro q o hit checked run a b e r
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  exact paid (u := u) (pos := pos) hi mark g f low run e r

#print axioms separation
end LTF.TOP3.Command.Heredity
