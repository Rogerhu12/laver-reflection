import LTF.TOP3.FiberPeriod

/-! T3-R. Reduce a column by a multiple of the first return. On
the remaining interval the row is strictly increasing, so comparison
with its midpoint can be made on either side of the row map. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)


section
open LTF.D.Internal
open LTF.D.Internal.Step (active multipleZero shiftValue)

private theorem shiftRule {n : Nat} (s c a p q b z : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.and (.lt a (two s)) (.and (.lt p (two s))
      (.and (C (two s) c a p (.num 0)) (.and (.lt q (two s)) (.and (dividesF p q)
      (.and (.lt (.add q b) (two s)) (C (two s) c a b z))))))))
      (C (two s) c a (.add q b) z)) := by
  let d := two s
  let p₀ := Form.and (tableOK s c) (.and (.lt a d) (.and (.lt p d)
    (.and (C d c a p (.num 0)) (.and (.lt q d) (.and (dividesF p q)
    (.and (.lt (.add q b) d) (C d c a b z)))))))
  have h := Proof.here p₀ []
  have f := h.fst
  have t : Proof [p₀] (active d c a) :=
    .pair f.snd.snd.snd (.pair f.snd.fst h.snd.fst)
  have k := h.snd.snd.snd
  have e := multipleZero t h.snd.snd.fst k.fst k.snd.fst k.snd.snd.fst
  exact .intro (shiftValue t e k.snd.snd.snd.fst k.snd.snd.snd.snd)

end

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


theorem shift (h : Table s c) (ha : lt a (pow (num 2) s))
    (hp : lt i (pow (num 2) s)) (e : Entry s c a i (num 0))
    (m : ∃ q, j = mul i q) (b : lt (add j x) (pow (num 2) s))
    (k : Entry s c a x z) : Entry s c a (add j x) z := by
  let ρ := ext z (ext x (ext j (ext i (ext a (ext c (ext s Fin.elim0))))))
  have q := sound (shiftRule (n := 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2)
    (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,sat_ex,tableAt,C,sat_entry,dividesF,val_lift] at q
  exact q ⟨h,ha,hp,e,lt_of_le_of_lt (le_add_right _ _) b,m,b,k⟩

theorem reduce (h : Table (S j) c) (ha : lt a (pow (num 2) (S j)))
    (g : Act (S j) c a i j) (b : lt x (pow (num 2) (S j)))
    (r : Rem (S i) x u) (e : Entry (S j) c a x z) : Entry (S j) c a u z := by
  rcases weak h ha g with m|rfl
  · obtain ⟨w,_,q⟩ := value h ha (lt_of_le_of_lt r.below b)
    obtain ⟨_,v,t⟩ := r
    rw [add_comm] at t
    rw [t] at b e
    have l := shift h ha (pow_lt_pow_two (succ_lt_succ m)) (saturated h ha g m)
      ⟨v,rfl⟩ b q
    rw [Digit.unique e l]
    exact q
  · have d : u = x := r.unique ⟨b,num 0,by rw [mul_zero,add_zero]⟩
    rw [d]
    exact e

theorem strict (h : Table s c) (ha : lt a (pow (num 2) s))
    (g : Act s c a i j) (xy : lt x y) (b : lt y (pow (num 2) (S i)))
    (e : Entry s c a x z) (f : Entry s c a y w) : lt z w := by
  let P := fun n => ∀ v, lt x n → lt n (pow (num 2) (S i)) → Entry s c a n v → lt z v
  have d : Definable₂ (Entry s c a) := dpEntry (dt_const a) (dt_var 0) (dt_var 1)
  have dP : Definable P := by
    unfold P
    definable
  have k : P y := by
    apply induction_on y dP
    · exact fun _ r => (not_lt_of_le (zero_le _) r).elim
    intro n ih v l t u
    have bn := lt_of_lt_of_le t (pow_le_pow_two (succ_le_of_lt g.1))
    obtain ⟨q,_,q₀⟩ := value h ha (lt_trans (lt_succ_self _) bn)
    have ne : v ≠ num 0 := fun h₀ => noZero h ha g t (zero_lt_succ n) (h₀ ▸ u)
    have r := rise h ha bn q₀ u ne
    rcases lt_succ.mp l with p|rfl
    · exact lt_trans (ih _ p (lt_trans (lt_succ_self _) t) q₀) r
    · rw [Digit.unique e q₀]
      exact r
  exact k _ xy b f

theorem halves (h : Table (S j) c) (ha : lt a (pow (num 2) (S j)))
    (g : Act (S j) c a i j) (mid : Entry (S j) c a (pow (num 2) i) (pow (num 2) j))
    (b : lt x (pow (num 2) (S j))) (e : Entry (S j) c a x z) :
    bit x i ↔ bit z j := by
  obtain ⟨u,r⟩ := remainder (S i) x
  have k := reduce h ha g b r e
  rw [r.digit,digitBound (valueLt h ha b e)]
  constructor
  · rintro (l|eq)
    · exact le_of_lt (strict h ha g l r.1 mid k)
    · rw [eq] at mid
      exact .inr (Digit.unique mid k)
  intro m
  apply le_of_not_lt
  intro t
  exact not_lt_of_le m (strict h ha g t (pow_lt_pow_two (lt_succ_self _)) k mid)

#print axioms halves
end LTF.TOP3.Trial.Binary
