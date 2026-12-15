import LTF.TOP3.FiberRemainder

/-! T3-R. An arbitrary unsaturated row has no earlier positive zero
below twice its power input. At the last image position of a table
there is a zero at this doubled input if it lies inside the table. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)


section
open LTF.D.Internal
open LTF.D.Internal.Step (active sameResidue changeZero)

private theorem moveReturn {n : Nat} (s c t x j a : Term n) :
    Proof [] (.imp (.and (.and (tableOK s c) (.lt a (two s))) (.and (valueF s x j)
        (.and (dividesF (two x) (two t)) (.and (.lt j (two s))
          (.and (.lt t s) (C (two s) c a j (.num 0)))))))
      (C (two s) c a (two t) (.num 0))) := by
  let p := Form.and (.and (tableOK s c) (.lt a (two s))) (.and (valueF s x j)
    (.and (dividesF (two x) (two t)) (.and (.lt j (two s))
      (.and (.lt t s) (C (two s) c a j (.num 0))))))
  have h := Proof.here p []
  have f := h.fst.fst
  have g := h.snd.snd
  have act : Proof [p] (active (two s) c a) :=
    .pair f.snd.snd.snd (.pair f.snd.fst h.fst.snd)
  have dd : Proof [p] (dividesF (two s) (two s)) :=
    divIntro (.num 1) (sym (mulOneRight _))
  exact .intro (changeZero act dd h.snd.fst g.fst g.snd.fst
    (Projection.powerLt g.snd.snd.fst) (sameResidue _ _) (sameResidue _ _) g.snd.snd.snd)

end

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


private theorem returnAtPower (h : Table s c) (ha : lt a (pow (num 2) s)) (ht : lt t s)
    (small : lt j (pow (num 2) (S t))) (pos : lt (num 0) j)
    (zero : Entry s c a j (num 0)) :
    Entry s c a (pow (num 2) t) (num 0) := by
  have ne : j ≠ num 0 := by
    intro e
    rw [e] at pos
    exact lt_irrefl _ pos
  have q := sound (valueExists (n := 2) (.var 1) (.var 0))
    (ext j (ext (S t) Fin.elim0)) small ne
  simp only [sat_ex,valueF,dividesF,sat_and,sat,two,Laver.Arith.next,val_lift,val,
    ext_zero] at q
  obtain ⟨x,hx,lo,hi⟩ := q
  have xt : le x t := lt_succ.mp hx
  have dvd : ∃ u, pow (num 2) t = mul (pow (num 2) x) u := by
    rcases xt with b|e
    · obtain ⟨r,hr⟩ := lt_iff_add.mp b
      exact ⟨pow (num 2) (S r),by rw [hr,pow_add]⟩
    · exact ⟨num 1,by rw [e,mul_one]⟩
  let ρ := ext a (ext j (ext x (ext t (ext c (ext s Fin.elim0)))))
  have move := sound (moveReturn (n := 6)
    (.var 5)
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,tableAt,C,sat_entry] at move
  simp only [valueF,dividesF,sat_ex,sat_and,sat,two,Laver.Arith.next,val_lift,val] at move
  exact move ⟨⟨h,ha⟩,⟨lt_of_le_of_lt xt ht,lo,hi⟩,dvd,
    lt_of_lt_of_le small (pow_le_pow_two (succ_le_of_lt ht)),ht,zero⟩

theorem noZero (h : Table s c) (ha : lt a (pow (num 2) s)) (act : Act s c a t v)
    (small : lt j (pow (num 2) (S t))) (pos : lt (num 0) j) :
    ¬ Entry s c a j (num 0) := by
  intro zero
  have atPower := returnAtPower h ha act.1 small pos zero
  obtain ⟨z,read,_,_,odd⟩ := act.2
  have eq : z = num 0 := Digit.unique read atPower
  exact odd ⟨num 0,eq.trans (mul_zero _).symm⟩

theorem weak (h : Table s c) (ha : lt a (pow (num 2) s)) (g : Act s c a i j) : le i j := by
  let P := fun n => ∀ r, Act s c a n r → le n r
  have d : Definable₂ (Act s c a) := dpAct (dt_const a) (dt_var 0) (dt_var 1)
  have dP : Definable P := by
    unfold P le
    definable
  have k : P i := by
    apply induction_on i dP
    · exact fun _ _ => zero_le _
    intro n ih r e
    obtain ⟨u,k,l⟩ := lowerAct h ha (lt_succ_self _) e
    exact succ_le_of_lt (lt_of_le_of_lt (ih _ k) l)
  exact k _ g

theorem saturated (h : Table (S j) c) (ha : lt a (pow (num 2) (S j)))
    (g : Act (S j) c a i j) (m : lt i j) :
    Entry (S j) c a (pow (num 2) (S i)) (num 0) := by
  have b := succ_lt_succ m
  obtain ⟨z,hz,e⟩ := value h ha (pow_lt_pow_two b)
  by_cases n : z = num 0
  · exact n ▸ e
  have q := sound (valueExists (n := 2) (.var 1) (.var 0))
    (ext z (ext (S j) Fin.elim0)) hz n
  simp only [sat_ex,valueF,dividesF,sat_and,sat,two,Laver.Arith.next,val_lift,val,
    ext_zero] at q
  obtain ⟨y,hy,r⟩ := q
  have t : Act (S j) c a (S i) y := ⟨b,z,e,hy,r⟩
  exact (not_lt_of_le (lt_succ.mp hy) (strictAct h ha (lt_succ_self _) g t)).elim

#print axioms noZero
#print axioms weak
#print axioms saturated
end LTF.TOP3.Trial.Binary
