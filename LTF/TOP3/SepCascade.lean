import LTF.TOP3.SepRise

/-! The two limit blocks used by the test are fixed by every
action permitted in the command calculus. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command LTF.TOP3.Command.Names
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord mem comparable ord_inj mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v x i j k a u r b n y m : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

def second (M : Type) [Ops M] := ord (num 2) (num 0 : M)

theorem oneTwo : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem cascadeYes (low : lt (cascade j k a r u) d) (hi : lt (num 2) h)
    (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (J : Load w j (beta (num 0))) (K : Load w k (omega M)) (A : Load w a (second M))
    (path : (frame L p d).Step (num 13) w z) :
    (signs L p v hd (cascade j k a r u)).pos z := by
  have top := (conjLow low).2
  have mid := (conjLow top).2
  obtain ⟨c,x₀,e₀⟩ := Frame.parts (i := 11) (j := 2) path
  obtain ⟨b,x₁,e₁⟩ := Frame.parts (i := 9) (j := 2) x₀
  obtain ⟨q,x₂,e₂⟩ := Frame.parts (i := 7) (j := 2) x₁
  have p₀ := memYes g hd (conjLow low).1 J K (memOmega.mpr ⟨_,rfl⟩)
  have p₁ := memYes g hd (conjLow top).1 K A (comparable.mpr (.inl oneTwo))
  have p₂ := riseYes g hd f (conjLow mid).1 kr ku ru (lt_trans oneTwo hi) K x₂
  have p₃ := riseYes g hd f (conjLow mid).2 ar au ru hi A x₂
  exact f.andYes low e₀ ((signs L p v hd _).pos.stable x₀ p₀)
    (f.andYes top e₁ ((signs L p v hd _).pos.stable x₁ p₁) (f.andYes mid e₂ p₂ p₃))

theorem includes (low : lt (conj (holds x n) (filterAt x j k a r u)) d)
    (hi : lt (num 2) h) (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (J : Load w j (beta (num 0))) (K : Load w k (omega M)) (A : Load w a (second M))
    (N : Load w n (omega M)) (X : Load w x (beta y)) (ne : y ≠ num 0)
    (path : (frame L p d).Step (num 17) w z) :
    (signs L p v hd (conj (holds x n) (filterAt x j k a r u))).pos z := by
  have sel := (conjLow low).2
  have diff := (conjLow sel).1
  obtain ⟨c,x₀,e₀⟩ := Frame.parts (i := 15) (j := 2) path
  obtain ⟨b,x₁,e₁⟩ := Frame.parts (i := 13) (j := 2) x₀
  have p₀ := memYes g hd (conjLow low).1 X N (memOmega.mpr ⟨_,rfl⟩)
  have p₁ : (signs L p v hd (opposite (equal x j))).pos w := by
    rw [f.flip diff]
    exact eqNo g hd (insideNeg diff) X J (fun e => ne (ord_inj e).2)
  have p₂ := cascadeYes g hd f (conjLow sel).2 hi kr ku ar au ru J K A x₁
  exact f.andYes low e₀ ((signs L p v hd _).pos.stable x₀ p₀)
    (f.andYes sel e₁ ((signs L p v hd _).pos.stable x₁ p₁) p₂)

omit g in
theorem rejectZero (low : lt (conj (holds x n) (filterAt x j k a r u)) d)
    (eq : (signs L p v hd (equal x j)).pos w)
    (path : (frame L p d).Step (num 5) w z) :
    (signs L p v hd (conj (holds x n) (filterAt x j k a r u))).neg z := by
  have sel := (conjLow low).2
  obtain ⟨c,x₀,e₀⟩ := Frame.parts (i := 3) (j := 2) path
  obtain ⟨b,x₁,e₁⟩ := Frame.parts (i := 1) (j := 2) x₀
  exact f.andNo low e₀ (.inr (f.andNo sel e₁ (.inl (f.double (conjLow sel).1 x₁ eq))))

#print axioms cascadeYes
end LTF.TOP3.Sep
