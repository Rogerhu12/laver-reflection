import LTF.TOP3.SepBody

/-! Discharge the actual quantifiers of the separation code. The four
outer changes use the original assignment transitions, and the inner
response remains a free challenge at any future column. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command LTF.TOP3.Command.Names
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord mem comparable ord_inj mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v x i j k a u r b n y m : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

def fixedInput (L : Series T h H l) (p : lt (num 0) h) (d j k a n : M) (hi : lt (num 2) h) :
    Test (frame L p d) where
  holds w := Load w j (beta (num 0)) ∧ Load w k (omega M) ∧
    Load w a (second M) ∧ Load w n (omega M)
  stable := by
    rintro _ _ _ e ⟨J,K,A,N⟩
    exact ⟨J.stable e,K.stable e,A.stable e,N.stable e⟩
  cov := by
    rintro w z move ⟨J,K,A,N⟩
    change Point.Move w z at move
    obtain ⟨i,row,col,arg⟩ := move
    have sm := z.front.bound (zero_le _)
    rw [col] at sm
    have z0 := J.move row sm arg
    have z1 := K.move row sm arg
    have z2 := A.move row sm arg
    have z3 := N.move row sm arg
    have h2 := hi
    have h1 := lt_trans oneTwo h2
    have hs := startLow w
    rw [betaPush p hs row] at z0
    rw [omegaPush h1 hs row] at z1 z3
    unfold second at z2
    rw [fixedOrd h2 hs row] at z2
    exact ⟨z0,z1,z2,z3⟩

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem existentialNo (low : lt (existsC b (quant x (body x j k a r u n b))) d)
    (hi : lt (num 2) h)
    (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (jx : j ≠ x) (kx : k ≠ x) (ax : a ≠ x) (nx : n ≠ x) (bx : b ≠ x)
    (jb : j ≠ b) (kb : k ≠ b) (ab : a ≠ b) (nb : n ≠ b)
    (J : Load w j (beta (num 0))) (K : Load w k (omega M)) (A : Load w a (second M))
    (N : Load w n (omega M))
    (path : (frame L p d).Step (num 24) w z) :
    (signs L p v hd (existsC b (quant x (body x j k a r u n b)))).neg z := by
  obtain ⟨c,start,last⟩ := Frame.parts (i := 23) (j := 1) path
  apply f.double low last
  apply f.allYes (k := 22) (D := fixedInput L p d j k a n hi)
    (insideNeg low) start ⟨J,K,A,N⟩
  rintro w y z e ⟨J',K',A',N'⟩ hit
  obtain ⟨m,B⟩ := get y (exLow low).1
  rw [f.flip (subLow (insideNeg low))]
  exact universalNo g hd f (exLow low).2 hi kr ku ar au ru jx kx ax nx bx
    (J'.alt hit jb) (K'.alt hit kb) (A'.alt hit ab) (N'.alt hit nb) B e

theorem outerNo (low : lt (filterCode x j k a r u n b) d) (hi : lt (num 2) h)
    (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (jx : j ≠ x) (kx : k ≠ x) (ax : a ≠ x) (nx : n ≠ x) (bx : b ≠ x)
    (jb : j ≠ b) (kb : k ≠ b) (ab : a ≠ b) (nb : n ≠ b)
    (ak : a ≠ k) (aj : a ≠ j) (kj : k ≠ j)
    (jn : j ≠ n) (kn : k ≠ n) (an' : a ≠ n)
    (path : (frame L p d).Step (num 28) w z) :
    (signs L p v hd (filterCode x j k a r u n b)).neg z := by
  have ok (w : World L p d) : Ok s (w.col (num 0)) (omega M) :=
    ⟨w.front.bound (zero_le _),omegaDepth (lt_of_lt_of_le (lt_trans oneTwo hi) w.front.start)⟩
  unfold filterCode at low ⊢
  obtain ⟨v₁,a₁,A⟩ := install (y := second M) w (varLow low)
    ⟨w.front.bound (zero_le _),ordDepth _ (lt_of_lt_of_le hi w.front.start)
      (lt_of_lt_of_le p w.front.start)⟩
  apply counter (n := 27) hd f low path a₁
  intro z₁ e₁
  have k₁ := subLow low
  obtain ⟨v₂,a₂,K⟩ := install v₁ (varLow k₁) (ok _)
  apply counter (n := 26) hd f k₁ e₁ a₂
  intro z₂ e₂
  have k₂ := subLow k₁
  obtain ⟨v₃,a₃,J⟩ := install (y := beta (num 0)) v₂ (varLow k₂)
    ⟨v₂.front.bound (zero_le _),betaDepth (lt_of_lt_of_le p v₂.front.start)⟩
  apply counter (n := 25) hd f k₂ e₂ a₃
  intro z₃ e₃
  have k₃ := subLow k₂
  obtain ⟨v₄,a₄,N⟩ := install v₃ (varLow k₃) (ok _)
  apply counter (n := 24) hd f k₃ e₃ a₄
  intro z₄ e₄
  exact existentialNo g hd f (subLow k₃) hi kr ku ar au ru jx kx ax nx bx jb kb ab nb
    (J.alt a₄ jn) ((K.alt a₃ kj).alt a₄ kn) (((A.alt a₂ ak).alt a₃ aj).alt a₄ an') N e₄

theorem dynamicNo (low : lt (num instanceZF.form.code) d) (hi : lt (num 2) h)
    (path : (frame L p d).Step (num 28) w z) :
    (signs L p v hd (num instanceZF.form.code)).neg z := by
  rw [label] at low ⊢
  unfold coded at low ⊢
  apply outerNo g hd f low hi <;> first | exact path | exact distinct (by decide)

#print axioms dynamicNo
end LTF.TOP3.Sep
