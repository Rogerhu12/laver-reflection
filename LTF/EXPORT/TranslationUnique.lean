import LTF.EXPORT.TranslationUniqueLocal

/-! Functionality of an arbitrary internally checked numeral follows
by PA induction on its original index. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

private theorem nameDef : Definable₂ (Named (M := M)) := by
  change DP (fun e : Fin 2 → M =>
    Formed (e 1) ∧ Self (e 1) ∧
      ∀ y, y ≠ e 0 → Certificate (absentRow (e 1) y))
  apply dp_and
  · exact app₁ formedDefinable (dt_var 1)
  · apply dp_and
    · exact app₁ selfDefinable (dt_var 1)
    · apply dp_all
      exact dp_imp
        (dp_not (dp_eq (dt_var 0) (dt_var 1)))
        (app₁ certificateDefinable
          (dt_pair (dt_const (num 1))
            (dt_pair (dt_var 2) (dt_pair (dt_var 0) (dt_const (num 0))))))

private def ReadUnique (B c l k : M) :=
  ∀ u w, LTF.H.Seen B c l 4 [k,num 0,u] →
    LTF.H.Seen B c l 4 [k,num 1,w] →
      Named (num 0) u ∧ Named (num 1) w ∧
        UniqueName (num 0) u ∧ UniqueName (num 1) w

private theorem readUniqueDef (B c l : M) : Definable (ReadUnique B c l) := by
  have digit := LTF.H.digit_def B c
  unfold Definable ReadUnique LTF.H.Seen LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₂ nameDef
    | apply app₂ uniqueNameDef
    | apply app₂ digit
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem checkedNumeralUnique {B c l k u w : M}
    (ok : LTF.B.FromTape.Source.Checked B c l)
    (left : LTF.H.Seen B c l 4 [k,num 0,u])
    (right : LTF.H.Seen B c l 4 [k,num 1,w]) :
    Named (num 0) u ∧ Named (num 1) w ∧
      UniqueName (num 0) u ∧ UniqueName (num 1) w := by
  have read : ReadUnique B c l k := by
    apply induction_on k (readUniqueDef B c l)
    · intro u w left right
      rw [SchemeNumerals.readZero ok left,SchemeNumerals.readZero ok right]
      exact ⟨emptyNumeralNamed _,emptyNumeralNamed _,uniqueZero0,uniqueZero1⟩
    · intro k ih u w left right
      obtain ⟨p,hp,eu⟩ := SchemeNumerals.readSucc ok (zero_add (num 1)) left
      obtain ⟨q,hq,ew⟩ := SchemeNumerals.readSucc ok (add_zero (num 1)) right
      obtain ⟨nq,np,uq,up⟩ := ih q p hq hp
      rw [eu,ew]
      exact ⟨nextNumeralNamed _ _ np,nextNumeralNamed _ _ nq,
        uniqueNext 0 1 (by decide) np up,uniqueNext 1 0 (by decide) nq uq⟩
  exact read u w left right

theorem numeralUnique {k u w : M} (pair : NumeralPair k u w) :
    Named (num 0) u ∧ Named (num 1) w ∧
      UniqueName (num 0) u ∧ UniqueName (num 1) w := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows pair (builtRefl (num 0 : M))
  exact checkedNumeralUnique ok left right

#print axioms numeralUnique
end LTF.EXPORT.Translation
