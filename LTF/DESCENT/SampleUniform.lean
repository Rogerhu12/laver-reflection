import LTF.DESCENT.Sample

/-! Uniform definability with two parameters for the observation
relations.  Each arithmetic clause can be checked independently. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.RULES.LongTrial LTF.RULES.LongTrial.Number
variable {M : Type} [Ops M] [IsPA M]

theorem digitTupleDef : Definable₄ (fun u (_ : M) e a => Tuple (J u) e a) :=
  tupleDef (R := fun u (_ : M) => J u)
    (dp_bit (dt_var 0) (dt_pair (dt_var 2) (dt_var 3)))

private theorem dpJ {n : Nat} {u i v : (Fin n → M) → M}
    (hu : DT u) (hi : DT i) (hv : DT v) :
    DP (fun env => J (u env) (i env) (v env)) :=
  dp_bit hu (dt_pair hi hv)

private theorem dpTuple {n : Nat} {u e a : (Fin n → M) → M}
    (hu : DT u) (he : DT e) (ha : DT a) :
    DP (fun env => Tuple (J (u env)) (e env) (a env)) :=
  app₄ (R := fun u (_ : M) e a => Tuple (J u) e a)
    digitTupleDef hu (dt_const (num 0)) he ha

private theorem sampleIff (k : M) (E R F : M → M → Prop) (u : M) :
    Sample k E R F u ↔
      (∀ i, lt i k → (R i Number.block ↔ ∃ n, J u i n)) ∧
      (∀ i, lt i k → ∀ n m, J u i n → J u i m → n = m) ∧
      (lt origin k → J u origin (num 0)) ∧
      (∀ i, lt i k → lt (nextSlot i) k → ∀ n, J u i n → J u (nextSlot i) (S n)) ∧
      (∀ t i j, lt i k → lt j k → lt (witness (op t i j)) k →
        ∀ n m z, J u i n → J u j m → Act t n m z → J u (witness (op t i j)) z) ∧
      (∀ i j, lt i k → lt j k → ∀ n m, J u i n → J u j m → (E i j ↔ n = m)) ∧
      (∀ i j, lt i k → lt j k → ∀ m, J u j m → (R i j ↔ ∃ n, J u i n ∧ lt n m)) ∧
      (∀ c e, lt c k → lt e k → ∀ a, Tuple (J u) e a → (F c e ↔ Holds c a)) ∧
      (∀ t x c e, (t = num 3 ∨ t = num 4) →
        lt x k → lt c k → lt e k → lt (witness (seek t x c e)) k →
        ∀ a v, Tuple (J u) e a → J u x v → (∃ i, lt i v ∧ Mode t c (pair i a)) →
        R (witness (seek t x c e)) x ∧
          ∃ j, lt j v ∧ J u (witness (seek t x c e)) j ∧ Mode t c (pair j a)) := by
  constructor
  · intro h
    exact ⟨h.block,h.unique,h.zero,h.succ,h.act,h.eq,h.below,h.truth,h.find⟩
  rintro ⟨a,b,c,d,e,f,g,h,i⟩
  exact ⟨a,b,c,d,e,f,g,h,i⟩

variable {E R F : M → M → M → M → Prop}

private theorem blockDP (d : Definable₄ R) :
    Definable₄ (fun k r s u : M =>
      ∀ i, lt i k → (R r s i Number.block ↔ ∃ n, J u i n)) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply app₄ d
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem uniqueDP :
    Definable₄ (fun k r s u : M =>
      ∀ i, lt i k → ∀ n m, J u i n → J u i m → n = m) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem zeroDP :
    Definable₄ (fun k r s u : M =>
      lt origin k → J u origin (num 0)) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem succDP :
    Definable₄ (fun k r s u : M =>
      ∀ i, lt i k → lt (nextSlot i) k → ∀ n, J u i n → J u (nextSlot i) (S n)) := by
  unfold Definable₄ nextSlot S
  repeat' first
    | apply dpJ
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem actDP :
    Definable₄ (fun k r s u : M =>
      ∀ t i j, lt i k → lt j k → lt (witness (op t i j)) k →
        ∀ n m z, J u i n → J u j m → Act t n m z → J u (witness (op t i j)) z) := by
  unfold Definable₄ witness op
  repeat' first
    | apply dpJ
    | apply app₄ actDef
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem eqDP (d : Definable₄ E) :
    Definable₄ (fun k r s u : M =>
      ∀ i j, lt i k → lt j k → ∀ n m, J u i n → J u j m → (E r s i j ↔ n = m)) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply app₄ d
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_eq
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem belowDP (d : Definable₄ R) :
    Definable₄ (fun k r s u : M =>
      ∀ i j, lt i k → lt j k → ∀ m, J u j m → (R r s i j ↔ ∃ n, J u i n ∧ lt n m)) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply app₄ d
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_iff
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem truthDP (d : Definable₄ F) :
    Definable₄ (fun k r s u : M =>
      ∀ c e, lt c k → lt e k → ∀ a, Tuple (J u) e a → (F r s c e ↔ Holds c a)) := by
  unfold Definable₄
  repeat' first
    | apply dpJ
    | apply dpTuple
    | apply app₂ LTF.SUPPLY.Output.holdsDef
    | apply app₄ d
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem findDP (d : Definable₄ R) :
    Definable₄ (fun k r s u : M =>
      ∀ t x c e, (t = num 3 ∨ t = num 4) →
        lt x k → lt c k → lt e k → lt (witness (seek t x c e)) k →
        ∀ a v, Tuple (J u) e a → J u x v → (∃ i, lt i v ∧ Mode t c (pair i a)) →
        R r s (witness (seek t x c e)) x ∧
          ∃ j, lt j v ∧ J u (witness (seek t x c e)) j ∧ Mode t c (pair j a)) := by
  unfold Definable₄ witness seek
  repeat' first
    | apply dpJ
    | apply dpTuple
    | apply app₄ modeDef
    | apply app₄ d
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem sampleUniform (de : Definable₄ E) (dr : Definable₄ R) (df : Definable₄ F) :
    Definable₄ (fun k r s u => Sample k (E r s) (R r s) (F r s) u) := by
  simp only [Definable₄, sampleIff]
  exact dp_and (blockDP dr) (dp_and uniqueDP (dp_and zeroDP (dp_and succDP
    (dp_and actDP (dp_and (eqDP de) (dp_and (belowDP dr)
      (dp_and (truthDP df) (findDP dr))))))))

#print axioms sampleUniform
end LTF.DESCENT.Readout
