import LTF.TOP3.RunEval

/-! The actual truncated subtraction and iterated tail used as the
lookup instruction of Raw.A.makeStep. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B
variable {M : Type} [Ops M] {n : Nat}
  {a b c f : Raw.A} {x d i j k p q y z : M}

variable [IsPA M]

private def Minus (x y z : M) := add z y = x ∨ z = num 0 ∧ le x y

private theorem evalMinus (a b : Raw.A) (x : M) :
    Minus (eval a x) (eval b x) (eval (.sub a b) x) := by
  obtain ⟨u,v,h,g,e⟩ := readMinus (run (.sub a b) x)
  rw [value h,value g]
  exact e

private theorem minusZero (h : add z y = x) (l : le x y) : z = num 0 := by
  rcases zero_or_succ z with e|⟨t,rfl⟩
  · exact e
  rw [← h] at l
  exact (not_lt_of_le l (lt_add_of_pos_left (zero_lt_succ t) _)).elim

private theorem Minus.unique (h : Minus x y z) (g : Minus x y p) : z = p := by
  rcases h with h|⟨h,l⟩ <;> rcases g with g|⟨g,m⟩
  · exact add_right_cancel (h.trans g.symm)
  · exact (minusZero h m).trans g.symm
  · exact h.trans (minusZero g l).symm
  · exact h.trans g.symm

private theorem subSpec (x y : M) : Minus x y (sub x y) := by
  have h := evalMinus Raw.A.id.hd Raw.A.id.tl (pair x y)
  rw [fstOf (run Raw.A.id.hd _),sndOf (run Raw.A.id.tl _)] at h
  exact h

theorem atSub (a b : Raw.A) (x : M) : eval (.sub a b) x = sub (eval a x) (eval b x) :=
  (evalMinus a b x).unique (subSpec ..)

theorem subAdd (x y : M) : sub (add x y) x = y :=
  (subSpec ..).unique (.inl (add_comm ..))

private def peel : Raw.A := .comp Raw.A.id.tl Raw.A.id.tl.tl

private theorem peelAt (x i y : M) : eval peel (pair x (pair i y)) = tl y := by
  simp only [peel,atComp,atTl,atId,tlPair]

private theorem independent (x z a i : M) : iter peel x a i = iter peel z a i := by
  have e := iterDef peel x a
  have f := iterDef peel z a
  let Q := fun k => ∃ y, iter peel x a k = y ∧ iter peel z a k = y
  have q : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_and
    · apply app₂ e <;> definable
    · apply app₂ f <;> definable
  suffices Q i by
    obtain ⟨_,h,g⟩ := this
    exact h.trans g.symm
  apply induction_on _ q
  · exact ⟨_,iterZero ..,iterZero ..⟩
  · rintro k ⟨y,h,g⟩
    exact ⟨tl y,by rw [iterNext,peelAt,h],by rw [iterNext,peelAt,g]⟩

private def dropping : Raw.A := .iter Raw.A.id.tl Raw.A.id.hd Raw.A.id.tl

noncomputable def tails (a i : M) := eval dropping (pair a i)

private theorem tailsIff (x a i : M) : tails a i = iter peel x a i := by
  unfold tails dropping Raw.A.iter
  rw [atPrim,fstOf (run Raw.A.id.hd _),sndOf (run Raw.A.id.tl _)]
  exact independent ..

theorem tailsZero (a : M) : tails a (num 0) = a :=
  (tailsIff (num 0) ..).trans (iterZero ..)

theorem tailsNext (a i : M) : tails a (S i) = tl (tails a i) := by
  rw [tailsIff (num 0),iterNext,peelAt,← tailsIff]

theorem dpTails {a k y : (Fin n → M) → M} (h : DT a) (f : DT k) (g : DT y) :
    DP (fun e => tails (a e) (k e) = y e) :=
  app₂ (R := fun i j : M => eval dropping i = j) (evalDef dropping) (dt_pair h f) g

theorem tailsPair (x y k : M) : tails (pair x y) (S k) = tails y k := by
  let Q := fun i => ∃ z, tails (pair x y) (S i) = z ∧ tails y i = z
  have d : Definable Q := by
    unfold Definable Q S
    apply dp_ex
    apply dp_and <;> apply dpTails <;> definable
  suffices Q k by
    obtain ⟨_,h,g⟩ := this
    exact h.trans g.symm
  apply induction_on k d
  · exact ⟨y,by rw [tailsNext,tailsZero,tlPair],tailsZero _⟩
  · rintro i ⟨z,h,g⟩
    exact ⟨tl z,by rw [tailsNext,h],by rw [tailsNext,g]⟩

theorem atPos (a b : Raw.A) (x : M) :
    eval (.atPos a b) x = hd (tails (eval a x) (eval b x)) := by
  unfold Raw.A.atPos Raw.A.iter
  rw [atHd,atPrim,tailsIff x] <;> rfl

#print axioms atPos
#print axioms tailsPair
end LTF.TOP3.Run
