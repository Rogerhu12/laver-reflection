import LTF.E.ActionLaws

/-! Interpret the seven coordinates of a positive cell in PA and
remove a left product by a row fixing the possible output coordinates.
The visit path is immaterial for that direction of the comparison. -/
namespace LTF.E.Coded.PAQuery
open LTF.A.Model
open Laver.Arith (Term Form)
open LTF.D.Internal (actionF)
variable {R : Type} [Ops R] {n : Nat}

def BelowM (x b : R) : Prop :=
  x = num 0 ∨ ∃ p a, x = code p a ∧ lt (a 5) b

theorem sat_belowF (ρ : Fin n → R) (x b : Term n) :
    sat ρ (belowF x b) ↔ BelowM (val ρ x) (val ρ b) := by
  change sat ρ (eitherF (.eq x (.num 0))
    (unpack7 x (.lt (at6 n 5) (raise7 b)))) ↔ _
  simp only [sat_eitherF, sat_unpack7, sat, val, val_at6, val_raise7, BelowM]

def Moves (s M P x y : R) : Prop :=
  (x = num 0 ∧ y = num 0) ∨
    ∃ p a, x = code p a ∧ ∃ q b, y = code q b ∧
      Act s M P p q ∧ ∀ i, Act s M P (a i) (b i)

theorem sat_moves (ρ : Fin n → R) (s M P x y : Term n) :
    sat ρ (movesF s M P x y) ↔
      Moves (val ρ s) (val ρ M) (val ρ P) (val ρ x) (val ρ y) := by
  let f := actionF (raise7 (raise7 s)) (raise7 (raise7 M)) (raise7 (raise7 P))
  change sat ρ (eitherF (.and (.eq x (.num 0)) (.eq y (.num 0)))
    (unpack7 x (unpack7 (raise7 y)
      (.and (f (raise7 (point n)) (point (n+7)))
        (sixF fun i => f (raise7 (at6 n i)) (at6 (n+7) i)))))) ↔ _
  simp only [f, sat_eitherF, sat_unpack7, sat_and, sat_sixF, sat_action, sat, val,
    val_point, val_at6, val_raise7, Moves]

def Projected (s M P w x y : R) : Prop :=
  ∃ q, Entry s M w P q ∧ Moves s M q x y

theorem sat_projected (ρ : Fin n → R) (s M P w x y : Term n) :
    sat ρ (projected s M P w x y) ↔
      Projected (val ρ s) (val ρ M) (val ρ P) (val ρ w) (val ρ x) (val ρ y) := by
  simp only [projected, sat_ex, sat_and, sat_entry, sat_moves, val_lift, val,
    ext_zero, Projected]

variable [IsPA R] {h t b c x y s M P w : R}

theorem code_ne_zero (p : R) (a : Fin 6 → R) : code p a ≠ num 0 := by
  have e : lt (num 0) (code p a) := pair_pos _ _
  intro eq
  rw [eq] at e
  exact lt_irrefl _ e

theorem code_inj {p q : R} {a b : Fin 6 → R} (e : code p a = code q b) :
    p = q ∧ a = b := by
  obtain ⟨m,t⟩ := pair_inj e
  obtain ⟨a₀,t⟩ := pair_inj t
  obtain ⟨a₁,t⟩ := pair_inj t
  obtain ⟨a₂,t⟩ := pair_inj t
  obtain ⟨a₃,t⟩ := pair_inj t
  obtain ⟨a₄,t⟩ := pair_inj t
  have a₅ := (pair_inj t).1
  refine ⟨m,funext fun i => ?_⟩
  match i with
  | 0 => exact a₀
  | 1 => exact a₁
  | 2 => exact a₂
  | 3 => exact a₃
  | 4 => exact a₄
  | 5 => exact a₅

theorem output_bounds (hy : ValidM h t y) (hb : BelowM y b) (hc : lt b c)
    {q : R} {a : Fin 6 → R} (e : y = code q a) : lt q c ∧ ∀ i, lt (a i) c := by
  have nz : y ≠ num 0 := by rw [e]; exact code_ne_zero q a
  obtain ⟨p,v,ev,_,g,inc,_⟩ := hy.resolve_left nz
  obtain ⟨u,z,ez,top⟩ := hb.resolve_left nz
  obtain ⟨pq,va⟩ := code_inj (ev.symm.trans e)
  subst q
  subst a
  obtain ⟨_,ezv⟩ := code_inj (ez.symm.trans ev)
  rw [ezv] at top
  have upper := lt_trans top hc
  have low (i : Fin 6) : lt (v i) c := by
    by_cases last : i = 5
    · rwa [last]
    · exact lt_trans (inc i 5 (num_lt.mpr (by omega))) upper
  exact ⟨lt_trans g (low 0),low⟩

/-- The statement is independent of x. In particular zero and every
positive code are handled by the same row comparison. -/
theorem projected_iff (L : ActionLaws s M)
    (hp : lt P (pow (num 2) s)) (hw : lt w (pow (num 2) s))
    (hf : ∀ z, lt z c → Act s M w z z)
    (hy : ValidM h t y) (hb : BelowM y b) (hc : lt b c) :
    Projected s M P w x y ↔ Moves s M P x y := by
  have get : Projected s M P w x y ↔ Moves s M (L.star w P) x y := by
    constructor
    · rintro ⟨q,e,m⟩
      rwa [(L.star_def hw hp q).mp e]
    · exact fun m => ⟨_,(L.star_def hw hp _).mpr rfl,m⟩
  rw [get, Moves, Moves]
  refine or_congr Iff.rfl (exists_congr fun p => exists_congr fun a =>
    and_congr Iff.rfl (exists_congr fun q => exists_congr fun v => ?_))
  by_cases e : y = code q v
  · obtain ⟨g,u⟩ := output_bounds hy hb hc e
    exact and_congr Iff.rfl (and_congr (L.cancel hp hw hf g)
      (forall_congr' fun i => L.cancel hp hw hf (u i)))
  · exact iff_of_false (fun h => e h.1) (fun h => e h.1)

end LTF.E.Coded.PAQuery
