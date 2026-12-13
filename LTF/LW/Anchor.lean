import LTF.L1.Clock
import LTF.Endpoint.Fixed
import LTF.A.Numerals

/-! The first group sees the matrix even when its answer bit is off.
Its smallest possible constructor already pays for E's fixed anchor.
Here and below all arithmetic variables range over arbitrary PA models. -/
namespace LTF.LW
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (r candidate test)
open LTF.F.Joint.Decode (diagramBits profile countAt groups shrink pop)
open LTF.F.Internal (Valuation)

variable {M : Type} [Ops M] [IsPA M]

private theorem pairMono {x y u v : M} (h : le x u) (k : le y v) :
    le (pair x y) (pair u v) :=
  le_trans (mul_le_mul_right (pow_le_pow_two h) _)
    (mul_le_mul_left (add_le_add_right (mul_le_mul_left k _) _) _)

private theorem tagBound {k : Nat} (hk : 6 ≤ k) (x y : M) :
    le (node 6 (num 0) (num 0)) (node k x y) := by
  have lo : le (num 6 : M) (num k) := by
    rcases Nat.eq_or_lt_of_le hk with e|e
    · rw [e]
      exact le_refl _
    · exact .inl (sound (A.Outer.ltNum e) (M := M) Fin.elim0)
  exact pairMono lo (pairMono (zero_le x) (zero_le y))

private theorem matrixBound {b p v c z : M}
    (step : (diagramBits M).localStep b p v c z) :
    le (node 6 (num 0) (num 0)) c := by
  rcases step with ⟨e,_⟩|⟨x,y,e,_⟩|⟨x,y,e,_⟩|⟨x,y,e,_⟩|⟨x,y,e,_⟩|⟨x,y,e,_⟩|⟨x,y,e,_⟩
  · rw [e]
    exact tagBound (k := 10) (by decide) _ _
  · rw [e]
    exact tagBound (k := 6) (by decide) _ _
  · rw [e]
    exact tagBound (k := 7) (by decide) _ _
  · rw [e]
    exact tagBound (k := 8) (by decide) _ _
  · rw [e]
    exact tagBound (k := 9) (by decide) _ _
  · rw [e]
    exact tagBound (k := 11) (by decide) _ _
  · rw [e]
    exact tagBound (k := 12) (by decide) _ _

private def minimumBlock : Term 0 :=
  G.UnitPA.pack (.num 0) (G.UnitPA.pack (.num 6) (G.UnitPA.pack (.num 0) (.num 0)))

private theorem normalize (t : Term 0) :
    val (M := M) Fin.elim0 t = num (t.eval empty) :=
  sound (A.Outer.norm t) Fin.elim0

/-- The zero-th group supplies the root, its index bound, and the
local rule for this root on the selected list, with no sign premise. -/
theorem blockBound (ρ : Fin 6 → M) (ctx : SatCtx ρ r.plan.localCtx) :
    le (num 385) (ρ 5) := by
  have loaded : sat ρ (Valuation.numeric (groups test)) := ctx _ (.head _)
  rw [Valuation.numeric,sat_ex] at loaded
  obtain ⟨u,hu⟩ := loaded
  have len := countAt candidate test ρ (ctx _ (.tail _ (.head _)))
  have pos : lt (num 0) (ρ 2) := by rw [len]; exact zero_lt_succ _
  obtain ⟨b,p,v,t,c,_,eq,hc,hz,seen,ok⟩ := profile test ρ u hu pos
  have root := matrixBound (ok c (ρ 0) hc hz seen)
  have code : pair (num 0) (node 6 (num 0) (num 0)) = (num 385 : M) :=
    normalize minimumBlock
  rw [eq,← code]
  exact pairMono (zero_le t) root

/-- W01. The two occurrences of the prefix successor are retained. -/
theorem baseTime : Proof r.selected (L1.Clock.fit (.num 165)) := by
  apply I.consequence
  intro N _ _ ρ ctx
  let σ : Fin 6 → N := fun i => ρ i.succ.succ
  have localAt : SatCtx σ r.plan.localCtx :=
    shrink (pop (pop (shrink (pop ctx))))
  have b : le (num 385) (ρ 7) := blockBound σ localAt
  have len : val ρ E.Coded.length = S (S (add (ρ 7) (ρ 6))) :=
    soundCtx (L1.Clock.selectedLength r) ρ ctx
  have endAt : val ρ (I.Query.lastIndex (.num 165) (.num 8)) = num 323 :=
    normalize (I.Query.lastIndex (.num 165) (.num 8))
  change ¬ lt (val ρ E.Coded.length) (val ρ (I.Query.lastIndex (.num 165) (.num 8)))
  rw [len,endAt]
  have small : lt (num 323 : N) (num 385) :=
    sound (A.Outer.ltNum (show 323 < 385 by decide)) Fin.elim0
  exact lt_asymm (lt_succ.mpr (.inl (lt_succ.mpr (.inl
    (lt_of_lt_of_le small (le_trans b (le_add_right _ _)))))))

#check baseTime
#print axioms baseTime
end LTF.LW
