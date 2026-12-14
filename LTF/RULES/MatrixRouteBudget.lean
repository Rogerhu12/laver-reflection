import LTF.TOP3.MatrixTrial

/-! The original profile-count route is impossible at peak at most seven.
No satisfiability of a failing Time context is asserted. -/
namespace LTF.RULES.MatrixRouteBudget
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Stack LTF.TOP3.Command.Syntax
variable {M : Type} [Ops M] [IsPA M] {K i n x : M}

private theorem firstBlank (h : Blank K (S (num 0)) x) :
    x = pair K (num 3) := by
  obtain ⟨u,v,bu,_,choice⟩ := Stack.more.mp h
  have equal : u = K :=
    (Stack.base (B := fun a : M => a = K) (R := Stack.addGuard) (x := u)).mp bu
  rcases choice with ⟨_,shape⟩|⟨bad,_⟩
  · simpa only [equal] using shape
  exact (not_lt_zero _ bad).elim

private theorem nextBlank (h : Blank K (S (S i)) x) :
    ∃ u, Blank K (S i) u ∧ x = pair u (num 0) := by
  obtain ⟨u,v,bu,_,choice⟩ := Stack.more.mp h
  rcases choice with ⟨bad,_⟩|⟨_,shape⟩
  · exact (succ_ne_zero _ bad).elim
  exact ⟨u,bu,shape⟩

private theorem before (r : Ready K (S (S i)) n) :
    Ready K (S i) (reserve n (num 0)) := by
  obtain ⟨x,y,blank,start,finish,path⟩ := r
  obtain ⟨u,lower,rfl⟩ := nextBlank blank
  have live := (livePair.mp start).1
  obtain ⟨v,valid,walk⟩ :=
    (roomNext (n := n) (g := num 0) live).mpr ⟨start,y,finish,path⟩
  exact ⟨u,v,lower,live,valid,walk⟩

private theorem reserveGrowth (positive : le (num 1) n) :
    le (pow (num 2) n) (reserve n (num 0)) := by
  apply le_of_not_lt
  intro small
  have bound := Wire.succMono (succ_le_of_lt small)
  rw [exactGuard,two_pow_succ] at bound
  have one : lt (num 1 : M) (pow (num 2) n) := by
    have t := pow_le_pow_two positive
    rw [← num_pow 2 1] at t
    exact lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 2)) t
  have strict : lt (S (pow (num 2) n))
      (add (pow (num 2) n) (pow (num 2) n)) :=
    add_lt_add_left one _
  exact not_lt_of_le bound strict

private theorem firstStrict (r : Ready K (S (num 0)) n) :
    lt (pow (num 2) n) K := by
  obtain ⟨x,y,blank,start,finish,path⟩ := r
  have shape := firstBlank blank
  rw [shape] at start path
  have base : Live K (num 0) K := liveZero.mpr (le_refl _)
  obtain ⟨v,valid,walk⟩ :=
    (roomNext (n := n) (g := num 3) base).mpr ⟨start,y,finish,path⟩
  have ceiling := short base valid walk
  have lower : le (S (pow (num 2) n)) (mul (num 2) (pow (num 2) n)) := by
    rw [two_mul]
    exact succ_le_of_lt (lt_add_of_pos_right _ (two_pow_pos n))
  have double : lt (mul (num 2) (pow (num 2) n))
      (mul (num 4) (pow (num 2) n)) :=
    mul_lt_mul_of_pos_right (num_lt.mpr (by decide : 2 < 4)) (two_pow_pos n)
  have clockBound : lt (S (pow (num 2) n)) (S (advance n (num 3))) := by
    rw [clock,← numeral 3]
    exact lt_of_le_of_lt lower double
  have advanceBound := lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp clockBound)
  exact lt_of_lt_of_le advanceBound
    (le_trans (le_add_left (ticks n (num 3)) (advance n (num 3))) ceiling)

/-- Each zero guard costs one genuine exponential, by internal PA induction. -/
theorem readyGrowth (K i t n : M) (positive : le (num 1) t)
    (size : le (tower t) n) (ready : Ready K (S i) n) :
    lt (tower (S (add t i))) K := by
  let P := fun j : M => ∀ t n a b,
    tower t = a → tower (S (add t j)) = b →
    le (num 1) t → le a n → Ready K (S j) n → lt b K
  have dp : Definable P := by
    unfold Definable P le S
    repeat' first
      | apply app₂ (towerDef (M := M))
      | apply app₂ (readyDef K)
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_add
      | apply dt_var
      | apply dt_const
  have all : P i := by
    apply induction_on i dp
    · intro t n a b eqA eqB positive size ready
      subst a b
      rw [add_zero,rise]
      exact lt_of_le_of_lt (pow_le_pow_two size) (firstStrict ready)
    intro j ih t n a b eqA eqB positive size ready
    subst a b
    have positiveN : le (num 1) n := le_trans positive (le_trans (towerLow t) size)
    have larger : le (tower (S t)) (reserve n (num 0)) := by
      rw [rise]
      exact le_trans (pow_le_pow_two size) (reserveGrowth positiveN)
    have previous := ih (S t) (reserve n (num 0)) _ _ rfl rfl
      (le_trans positive (le_of_lt (lt_succ_self _))) larger (before ready)
    simpa only [succ_add,add_succ] using previous
  exact all t n _ _ rfl rfl positive size ready

private theorem pairMono {a b c d : M} (left : le a c) (right : le b d) :
    le (pair a b) (pair c d) := by
  unfold pair
  exact le_trans (mul_le_mul_right (pow_le_pow_two left) _)
    (mul_le_mul_left (Wire.succMono (mul_le_mul_left right (num 2))) _)

private theorem boxLower (m : M) : le (num 16) (box m) := by
  have one : le (num 1 : M) (S m) := by
    rw [numeral 0]
    exact Wire.succMono (zero_le _)
  have two : le (num 2 : M) (S (S m)) := by
    rw [numeral 1,numeral 0]
    exact Wire.succMono (Wire.succMono (zero_le _))
  have sum : le (num 2 : M) (add (S m) (S m)) := by
    rw [show (num 2 : M) = add (num 1) (num 1) from num_add 1 1]
    exact Wire.plusMono one one
  have four : le (num 4 : M) (spread (S m)) := by
    rw [spread,show (num 4 : M) = pow (num 2) (num 2) from num_pow 2 2]
    exact pow_le_pow_two sum
  have windowBound : le (num 36 : M) (window m) := by
    change le (num (B.cons 2 4)) (window m)
    rw [B.HeadCheck.numCons,window]
    exact pairMono two four
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 16 < 36)))
    (le_trans windowBound (le_add_left ..))

theorem countSix (m : M) : le (tower (num 6)) (count m) := by
  have five : tower (num 5 : M) = num 65536 :=
    towerNextNum (a := 4) (b := 16) towerFour
  have index : le (num 65536 : M) (pair (box m) (box m)) := by
    rw [show (num 65536 : M) = pow (num 2) (num 16) from num_pow 2 16]
    exact le_trans (pow_le_pow_two (boxLower m)) (powPair ..)
  rw [numeral 5,rise,five,count]
  exact pow_le_pow_two index

open LTF.E.Coded.PAQuery (Table)
variable {s t h H l b d : M} {T : Table s t} {L : Series T h H l} {P : Slots T h M}

/-- Recovering the fixed Book at small peaks does not recover this route. -/
theorem noSmallRoute (p : Env.Finite P b) (small : le (peak d) (num 7)) :
    ¬ Matrix.Route L p d := by
  rintro ⟨w,z,path,_,blank,_,_⟩
  have ready : Ready (limit d) (S (peak d)) (Matrix.fullTime d) :=
    ⟨w.2.val,z.2.val,blank,w.2.property,z.2.property,path.2⟩
  have time : le (tower (num 6)) (Matrix.fullTime d) :=
    le_trans (countSix (add (peak d) (peak d))) (le_add_right ..)
  have impossible := readyGrowth (limit d) (peak d) (num 6) (Matrix.fullTime d)
    (le_of_lt (num_lt.mpr (by decide : 1 < 6))) time ready
  have indices : le (add (peak d) (peak d)) (S (add (num 6) (peak d))) := by
    have h := add_le_add_right small (peak d)
    simpa only [numeral 6,succ_add] using h
  exact not_lt_of_le (towerMono indices) impossible

theorem countSeven {m : M} (room : le (num 14) m) :
    le (tower (num 7)) (count m) := by
  have five : tower (num 5 : M) = num 65536 :=
    towerNextNum (a := 4) (b := 16) towerFour
  have first : le (num 16) (S (S m)) := by
    simpa only [← numeral] using Wire.succMono (Wire.succMono room)
  have large : le (num 65536) (box m) := by
    rw [show (num 65536 : M) = pow (num 2) (num 16) from num_pow 2 16]
    exact le_trans (pow_le_pow_two first)
      (le_trans (powPair (S (S m)) (spread (S m))) (le_add_left ..))
  have index := le_trans (pow_le_pow_two large) (powPair (box m) (box m))
  rw [numeral 6,rise,numeral 5,rise,five,count]
  exact pow_le_pow_two index

/-- The original peak-nine hypothesis is necessary for this exact
profile route, independently of any source or checker assumption. -/
theorem routePeak (p : Env.Finite P b) (route : Matrix.Route L p d) :
    le (num 9) (peak d) := by
  apply le_of_not_lt
  intro small
  rw [numeral 8] at small
  rcases lt_succ.mp small with lower|equal
  · rw [numeral 7] at lower
    exact noSmallRoute p (lt_succ.mp lower) route
  obtain ⟨w,z,path,_,blank,_,_⟩ := route
  have ready : Ready (limit d) (S (peak d)) (Matrix.fullTime d) :=
    ⟨w.2.val,z.2.val,blank,w.2.property,z.2.property,path.2⟩
  have room : le (num 14) (add (peak d) (peak d)) := by
    rw [equal,← num_add]
    exact le_of_lt (num_lt.mpr (by decide : 14 < 16))
  have time : le (tower (num 7)) (Matrix.fullTime d) :=
    le_trans (countSeven room) (le_add_right ..)
  have impossible := readyGrowth (limit d) (peak d) (num 7) (Matrix.fullTime d)
    (le_of_lt (num_lt.mpr (by decide : 1 < 7))) time ready
  have align : S (add (num 7) (peak d)) = add (peak d) (peak d) := by
    simp only [equal,← num_add,← numeral]
  rw [align] at impossible
  exact lt_irrefl _ impossible

#print axioms readyGrowth
#print axioms countSix
#print axioms noSmallRoute
#print axioms routePeak
end LTF.RULES.MatrixRouteBudget
