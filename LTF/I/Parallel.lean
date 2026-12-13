import LTF.I.OrdinaryInduction

/-! Simultaneous induction for the four sorts of ordinary translation
judgements. The index and every field are elements of the PA model. -/
namespace LTF.I.Translate.PAInd
open A.Model
variable {M : Type} [Ops M]

structure Inv (M : Type) where
  term : M → M → M → M → M → Prop
  matrix : M → M → M → Prop
  block : M → M → M → M → Prop
  answer : M → M → Prop

def termRow (t d j z p : M) :=
  pair (num 3) (pair t (pair d (pair j (pair z (pair p (num 0))))))

def matrixRow (t d p : M) :=
  pair (num 4) (pair t (pair d (pair p (num 0))))

def blockRow (k t d p : M) :=
  pair (num 5) (pair k (pair t (pair d (pair p (num 0)))))

def Good (R : Inv M) (x : M) : Prop :=
  x = num 0 ∨
  (∃ t d j z p, x = termRow t d j z p ∧ R.term t d j z p) ∨
  (∃ t d p, x = matrixRow t d p ∧ R.matrix t d p) ∨
  (∃ k t d p, x = blockRow k t d p ∧ R.block k t d p) ∨
  (∃ r q, x = result r q ∧ R.answer r q)

structure Defined (R : Inv M) : Prop where
  term : DP (fun e : Fin 6 → M => R.term (e 4) (e 3) (e 2) (e 1) (e 0))
  matrix : DP (fun e : Fin 4 → M => R.matrix (e 2) (e 1) (e 0))
  block : DP (fun e : Fin 5 → M => R.block (e 3) (e 2) (e 1) (e 0))
  answer : DP (fun e : Fin 3 → M => R.answer (e 1) (e 0))

theorem Defined.good {R : Inv M} (hd : Defined R) : Definable (Good R) := by
  rcases hd with ⟨ht,hm,hb,ha⟩
  unfold Definable Good termRow matrixRow blockRow result pair S
  definable <;> assumption

variable [IsPA M]

private theorem clash {i j : Nat} {a b : M} (h : pair (num i) a = pair (num j) b)
    (hne : i ≠ j) : False :=
  (sound (A.Outer.neNum hne) (M := M) Fin.elim0) (pair_inj h).1

theorem term_iff (R : Inv M) (t d j z p : M) :
    Good R (termRow t d j z p) ↔ R.term t d j z p := by
  constructor
  · rintro (he | ⟨_,_,_,_,_,he,h⟩ | ⟨_,_,_,he,_⟩ | ⟨_,_,_,_,he,_⟩ | ⟨_,_,he,_⟩)
    · exact (B.HeadCheck.nonzero _ _ he).elim
    · obtain ⟨rfl,e1⟩ := pair_inj (pair_inj he).2
      obtain ⟨rfl,e2⟩ := pair_inj e1
      obtain ⟨rfl,e3⟩ := pair_inj e2
      obtain ⟨rfl,e4⟩ := pair_inj e3
      obtain ⟨rfl,_⟩ := pair_inj e4
      exact h
    · exact (clash (i := 3) (j := 4) he (by decide)).elim
    · exact (clash (i := 3) (j := 5) he (by decide)).elim
    · exact (clash (i := 3) (j := 6) he (by decide)).elim
  · intro h
    right
    left
    exact ⟨t,d,j,z,p,rfl,h⟩

theorem matrix_iff (R : Inv M) (t d p : M) :
    Good R (matrixRow t d p) ↔ R.matrix t d p := by
  constructor
  · rintro (he | ⟨_,_,_,_,_,he,_⟩ | ⟨_,_,_,he,h⟩ | ⟨_,_,_,_,he,_⟩ | ⟨_,_,he,_⟩)
    · exact (B.HeadCheck.nonzero _ _ he).elim
    · exact (clash (i := 4) (j := 3) he (by decide)).elim
    · obtain ⟨rfl,e1⟩ := pair_inj (pair_inj he).2
      obtain ⟨rfl,e2⟩ := pair_inj e1
      obtain ⟨rfl,_⟩ := pair_inj e2
      exact h
    · exact (clash (i := 4) (j := 5) he (by decide)).elim
    · exact (clash (i := 4) (j := 6) he (by decide)).elim
  · intro h
    right
    right
    left
    exact ⟨t,d,p,rfl,h⟩

theorem block_iff (R : Inv M) (k t d p : M) :
    Good R (blockRow k t d p) ↔ R.block k t d p := by
  constructor
  · rintro (he | ⟨_,_,_,_,_,he,_⟩ | ⟨_,_,_,he,_⟩ | ⟨_,_,_,_,he,h⟩ | ⟨_,_,he,_⟩)
    · exact (B.HeadCheck.nonzero _ _ he).elim
    · exact (clash (i := 5) (j := 3) he (by decide)).elim
    · exact (clash (i := 5) (j := 4) he (by decide)).elim
    · obtain ⟨rfl,e1⟩ := pair_inj (pair_inj he).2
      obtain ⟨rfl,e2⟩ := pair_inj e1
      obtain ⟨rfl,e3⟩ := pair_inj e2
      obtain ⟨rfl,_⟩ := pair_inj e3
      exact h
    · exact (clash (i := 5) (j := 6) he (by decide)).elim
  · intro h
    right
    right
    right
    left
    exact ⟨k,t,d,p,rfl,h⟩

theorem answer_iff (R : Inv M) (r q : M) :
    Good R (result r q) ↔ R.answer r q := by
  constructor
  · rintro (he | ⟨_,_,_,_,_,he,_⟩ | ⟨_,_,_,he,_⟩ | ⟨_,_,_,_,he,_⟩ | ⟨_,_,he,h⟩)
    · exact (B.HeadCheck.nonzero _ _ he).elim
    · exact (clash (i := 6) (j := 3) he (by decide)).elim
    · exact (clash (i := 6) (j := 4) he (by decide)).elim
    · exact (clash (i := 6) (j := 5) he (by decide)).elim
    · obtain ⟨rfl,e1⟩ := pair_inj (pair_inj he).2
      obtain ⟨rfl,_⟩ := pair_inj e1
      exact h
  · intro h
    right
    right
    right
    right
    exact ⟨r,q,rfl,h⟩

theorem parallel {R : Inv M} (hd : Defined R)
    (step : ∀ c ∈ program, Stable (Good R) c) {r q : M}
    (h : sat (ext r (ext q Fin.elim0)) Translate.ordinary) : R.answer r q :=
  (answer_iff R r q).mp (ordinary hd.good (.inl rfl) step h)

end LTF.I.Translate.PAInd
