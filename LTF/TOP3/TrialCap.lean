import LTF.TOP3.TrialProject
import LTF.TOP3.ThresholdUse

/-! T3-R. An original failed trial cannot have an arithmetically
recognized period matrix with both witnesses below its level. Apply
this to the projection just above the first surviving action. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model
open LTF.F.Internal
open LTF.F.Live (failed)
open LTF.H6.Special (Instance)
open LTF.D.Internal.Supply (slots)
open LTF.E.Coded.PAQuery (Act)
variable {M : Type} [Ops M] [IsPA M] {k u i r x c s : M} {ρ : Fin 3 → M}

private theorem twoSmall (ρ : Fin 3 → M) (i r s rest q x c : M)
    (hr : r = pair s rest) (hb : ρ 2 = pair (num 2) q) (hx : lt x s) (hc : lt c s) :
    sat (ext (pair c (pair x (ρ 1))) (ext r (ext i ρ))) I.witnessBound := by
  apply F.Joint.Decode.bounded _ s rest (num 2) q hr hb
  intro j hj
  obtain ⟨l,ll,rfl⟩ := lt_num_iff.mp hj
  have e : l = 0 ∨ l = 1 := by omega
  rcases e with rfl|rfl
  · exact ⟨c,hc,gets_first ..⟩
  · rw [numeral 0]
    exact ⟨x,hx,gets_next c (gets_first ..)⟩

theorem excludeMatrix (first : Instance (ρ 2) (ρ 1) u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u)
    (hf : sat (ext r (ext i ρ)) failed) (rest : M) (hr : r = pair s rest)
    (hx : lt x s) (hc : lt c s) :
    ¬ sat (ext c (ext x (ext k Fin.elim0))) matrix.toForm := by
  intro ok
  obtain ⟨q,b,h⟩ := transportAt first fixed ok
  let z := pair c (pair x (ρ 1))
  have hz : Drops z (num 2) (ρ 1) := by
    rw [numeral 1,numeral 0]
    exact drops_next c (drops_next x (drops_start _))
  have p : sat (ext z ρ) I.datum.payload :=
    (SUPPLY.Numeric.payloadAt ρ z).mpr ⟨_,_,b,hz,h⟩
  have bound := twoSmall ρ i r s rest q x c hr b hx hc
  have miss : ¬ sat (ext r (ext i ρ)) I.datum.hit := ((sat_and ..).mp hf).2
  apply miss
  rw [Triple.hit,sat_ex]
  exact ⟨z,(sat_and ..).mpr ⟨bound,(I.sat_skip (ext i ρ) r z (skip I.datum.payload)).mpr
    ((I.sat_skip ρ i z I.datum.payload).mpr p)⟩⟩

/-- At each eligible input the matrix is already true at a strictly
smaller level. For the original index every such table code is at
least the upper level. -/
theorem projectedSize (first : Instance (ρ 2) (ρ 1) u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u)
    (hf : sat (ext r (ext i ρ)) failed) (η : Fin 33 → M) (checked : sat η slots.checked)
    (hr : η 31 = r) (hi : η 32 = i) (xi : lt x i) (kx : le k (S x)) :
    ∃ y t, Act (η 26) (η 25) (num 1) x y ∧ lt (S y) (η 26) ∧
      sat (ext t (ext (S y) (ext k Fin.elim0))) matrix.toForm ∧ le (η 26) t := by
  obtain ⟨rest,h,_⟩ := F.Joint.Decode.cap η checked
  obtain ⟨f,b,a⟩ := Trial.lastAction η checked
  rw [hi] at b
  obtain ⟨y,m,w⟩ := Trial.lowerAct f (Trial.tableOne f) (lt_of_lt_of_le xi b) a
  obtain ⟨_,_,top,_⟩ := a.2
  have sy := lt_of_le_of_lt (succ_le_of_lt w) top
  obtain ⟨t,q⟩ := Trial.projectMatrix f m kx
  exact ⟨y,t,m,sy,q,le_of_not_lt fun lt' =>
    excludeMatrix first fixed hf rest (hr.symm.trans h) sy lt' q⟩

theorem hostProjection (h : Host ρ) (first : Instance (ρ 2) (ρ 1) u)
    (fixed : Instance (num A.sigmaBlock.code) (pair (S x) (num 0)) u) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧ η 32 = val ρ H6.Time.count ∧
      ∃ y t, Act (η 26) (η 25) (num 1) x y ∧ lt (S y) (η 26) ∧
      sat (ext t (ext (S y) (ext (S x) Fin.elim0))) matrix.toForm ∧ le (η 26) t := by
  obtain ⟨r,hf⟩ := Host.failedAtCount ρ h
  obtain ⟨η,checked,hr,hi,_⟩ := SUPPLY.Numeric.firstColumnLarge ρ r _ hf
  have sm : lt (S x) (val ρ H6.Time.count) :=
    lt_of_lt_of_le (Inverse.threshold first fixed) (le_add_left _ _)
  exact ⟨η,checked,hi,projectedSize first fixed hf η checked hr hi
    (lt_trans (lt_succ_self x) sm) (le_refl (S x))⟩

#print axioms excludeMatrix
#print axioms hostProjection
end LTF.TOP3.High
