import LTF.TOP3.InverseThreshold
import LTF.TOP3.TrialSentence

/-! T3-R. The original coincidence branch is arithmetically true
as soon as a single trial exists at the actual count. No sequence
of successful trials is assumed. The payload keeps exactly the
level and the table code chosen in the period matrix. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.H6
open LTF.H6.Special (Instance decode substitution cons root returnToSource)
variable {M : Type} [Ops M] [IsPA M] {a b k u x c : M}

theorem transportAt (first : Instance b a u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u)
    (tested : sat (ext c (ext x (ext k Fin.elim0))) matrix.toForm) :
    ∃ q, b = pair (num 2) q ∧ Holds q (pair c (pair x a)) := by
  obtain ⟨d,p,y,h,e,g⟩ := fixed
  have r : (num A.sigmaBlock.code : M) = pair (num 2) (num (A.encodeBd matrix).code) :=
    num_pair 2 (A.encodeBd matrix).code
  obtain ⟨rfl,rfl⟩ := pair_inj (h.symm.trans r)
  obtain ⟨d',q,w,hb,e',f⟩ := first
  obtain ⟨rfl,rfl⟩ := pair_inj (e'.symm.trans e)
  let η := ext c (ext x (ext k Fin.elim0))
  have good : bv η (A.encodeBd matrix) := (bv_encodeBd η matrix).mpr tested
  have forced := Cutoff.eventually η (A.encodeBd matrix)
  rw [show bv η (A.encodeBd matrix) = True from propext (iff_true_intro good)] at forced
  refine ⟨q,hb,?_⟩
  have align (r : M) : Special.Aligned r (num 2) (pair c (pair x r))
      (pair c (pair x (num 0))) := by
    rw [numeral 1,numeral 0]
    exact cons (cons (root _) x) c
  exact returnToSource forced (substitution g (align _)) (substitution f (align _))

theorem realizeAt (first : Instance b a u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u)
    (yes : sat (ext k Fin.elim0) sigma) : H.Payload b a := by
  rw [sigma,sat_ex] at yes
  obtain ⟨x,h⟩ := yes
  obtain ⟨c,ok⟩ := (sat_ex ..).mp h
  obtain ⟨q,r,p⟩ := transportAt first fixed ok
  refine ⟨pair c (pair x a),num 2,q,r,?_,p⟩
  rw [numeral 1,numeral 0]
  exact drops_next c (drops_next x (drops_start a))

theorem recognizedAt (ρ : Fin 3 → M) (test : Test ρ) (first : Instance (ρ 2) (ρ 1) u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u) :
    sat ρ I.datum.truth := by
  have small : lt k (val ρ Time.count) :=
    lt_of_lt_of_le (Inverse.threshold first fixed) (le_add_left _ _)
  obtain ⟨r,tr⟩ := test
  have yes := trialPeriod ((trialInputs ..).mp tr) (le_of_lt (lt_trans small (lt_succ_self _)))
  exact (H.implementation_truth ρ).mpr (realizeAt first fixed yes)

/-- The input here is only the arithmetic pair of closed instances. -/
theorem coincidenceAt (ρ : Fin 3 → M) (test : Test ρ)
    (hit : sat ρ Special.coincidence) : sat ρ I.datum.truth := by
  rw [Special.coincidence,sat_ex] at hit
  obtain ⟨z,p⟩ := hit
  obtain ⟨f,r⟩ := (sat_and ..).mp p
  rw [I.Translation.recognized,sat_ex] at r
  obtain ⟨j,g⟩ := r
  exact recognizedAt (k := j) (u := z) ρ test (decode _ _ _ _ f) (decode _ _ _ _ g)

theorem specialAt (ρ : Fin 3 → M) (i r z : M) (test : Test ρ)
    (sp : sat (ext z (ext r (ext i ρ))) Binders.special) :
    sat ρ I.datum.truth := by
  rw [Binders.special,sat_ex] at sp
  obtain ⟨v,h⟩ := sp
  obtain ⟨q,h⟩ := (sat_ex ..).mp h
  obtain ⟨g,t⟩ := (sat_and ..).mp h
  have first : Instance (ρ 2) (ρ 1) v := decode _ _ _ _ g
  have spec := ((sat_and ..).mp t).1
  rw [A.Outer.bin,sat_sub,I.Translation.special,sat_ex] at spec
  obtain ⟨j,hj⟩ := spec
  have fixed : Instance (num A.sigmaBlock.code) (pair j (num 0)) v :=
    decode _ _ _ _ ((sat_and ..).mp hj).1
  exact recognizedAt ρ test first fixed

theorem readLocal (ρ : Fin 3 → M) (i r' z : M)
    (loc : SatCtx (ext z (ext r' (ext i ρ))) (Time.localCtx r.plan))
    (good : sat (ext z (ext r' (ext i ρ))) (I.Lines.interpreted truth)) :
    sat ρ I.datum.truth := by
  by_cases sp : sat (ext z (ext r' (ext i ρ))) Binders.special
  · have h := (host_iff ρ).mpr ⟨i,r',z,loc⟩
    obtain ⟨v,hf⟩ := Host.failedAtCount ρ h
    exact specialAt ρ i r' z ⟨v,((sat_and ..).mp hf).1⟩ sp
  · have no : sat (ext z (ext r' (ext i ρ))) (.neg Binders.special) := sp
    exact (Bypass.ordinaryClash ρ i r' z ((loc.cons good).cons no)).elim

theorem readLocalPA : Proof (I.Lines.interpreted truth :: Time.localCtx r.plan)
    I.datum.truth.lift.lift.lift := by
  apply I.consequence
  intro N _ _ ρ ctx
  let τ : Fin 3 → N := fun i => ρ i.succ.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) τ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  rw [split] at ctx ⊢
  rw [sat_lift,sat_lift,sat_lift]
  exact readLocal τ _ _ _ (F.Joint.Decode.pop ctx) (ctx _ (.head _))

#print axioms transportAt
#print axioms coincidenceAt
#print axioms readLocalPA
end LTF.TOP3.High
