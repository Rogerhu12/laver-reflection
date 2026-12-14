import LTF.SUPPLY.NumericGroups

/-! Shorten the requested count while retaining the same packed trial.
The bounded quantifier ranges shrink, and hit has no count dependence.
This permits an arbitrary numerical prefix at the exact requested length. -/
namespace LTF.SUPPLY.Numeric
open Laver.Arith LTF.A.Model LTF.F.Internal
open LTF.D.Internal (readF below)
open LTF.D.Internal.Supply
open LTF.F.Joint LTF.F.Joint.Decode
open LTF.F.Live (failed env trialGroup)

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

private def termAvoid (j : Nat) : Term n → Bool
  | .var i => decide (i.val ≠ j)
  | .num _ => true
  | .add x y => termAvoid j x && termAvoid j y
  | .mul x y => termAvoid j x && termAvoid j y
  | .pow x y => termAvoid j x && termAvoid j y

private def formAvoid (j : Nat) : {n : Nat} → Form n → Bool
  | _, .eq x y => termAvoid j x && termAvoid j y
  | _, .lt x y => termAvoid j x && termAvoid j y
  | _, .neg p => formAvoid j p
  | _, .imp p q => formAvoid j p && formAvoid j q
  | _, .all p => formAvoid (j+1) p

private theorem valAgree (t : Term n) (j : Nat) (ρ σ : Fin n → M)
    (same : ∀ i, i.val ≠ j → ρ i = σ i)
    (h : termAvoid j t = true) : val ρ t = val σ t := by
  revert h
  induction t with
  | var i =>
    intro h
    exact same i (of_decide_eq_true h)
  | num _ => intro _; rfl
  | add x y ih jh =>
    intro h
    have both := Bool.and_eq_true_iff.mp h
    change add (val ρ x) (val ρ y) = add (val σ x) (val σ y)
    rw [ih both.1,jh both.2]
  | mul x y ih jh =>
    intro h
    have both := Bool.and_eq_true_iff.mp h
    change mul (val ρ x) (val ρ y) = mul (val σ x) (val σ y)
    rw [ih both.1,jh both.2]
  | pow x y ih jh =>
    intro h
    have both := Bool.and_eq_true_iff.mp h
    change pow (val ρ x) (val ρ y) = pow (val σ x) (val σ y)
    rw [ih both.1,jh both.2]

private theorem extAgree (j : Nat) (ρ σ : Fin n → M)
    (same : ∀ i, i.val ≠ j → ρ i = σ i) (x : M) :
    ∀ i : Fin (n+1), i.val ≠ j+1 → ext x ρ i = ext x σ i := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · intro _
    rfl
  · intro hk
    change k.val + 1 ≠ j + 1 at hk
    exact same k (fun e => hk (congrArg (fun t : Nat => t + 1) e))

private theorem satAgree (p : Form n) :
    ∀ (j : Nat) (ρ σ : Fin n → M), formAvoid j p = true →
      (∀ i, i.val ≠ j → ρ i = σ i) → (sat ρ p ↔ sat σ p) := by
  induction p with
  | eq x y =>
    intro j ρ σ h same
    have both := Bool.and_eq_true_iff.mp h
    rw [sat,sat,valAgree x j ρ σ same both.1,valAgree y j ρ σ same both.2]
  | lt x y =>
    intro j ρ σ h same
    have both := Bool.and_eq_true_iff.mp h
    rw [sat,sat,valAgree x j ρ σ same both.1,valAgree y j ρ σ same both.2]
  | neg p ih =>
    intro j ρ σ h same
    exact not_congr (ih j ρ σ h same)
  | imp p q ih jh =>
    intro j ρ σ h same
    have both := Bool.and_eq_true_iff.mp h
    exact imp_congr (ih j ρ σ both.1 same) (jh j ρ σ both.2 same)
  | all p ih =>
    intro j ρ σ h same
    exact forall_congr' fun x =>
      ih (j+1) (ext x ρ) (ext x σ) h (extAgree j ρ σ same x)

def withCount (η : Fin 33 → M) (i : M) : Fin 33 → M :=
  fun j => if j.val = 32 then i else η j

private theorem countAgree (η : Fin 33 → M) (i : M) :
    ∀ j : Fin 33, j.val ≠ 32 → η j = withCount η i j := by
  intro j hj
  simp only [withCount,if_neg hj]

private def usableBody : Form 34 :=
  .ex (.and
    (readF (radix (.var 28) (.var 29)) (.var 31) (.var 1) (.var 0))
    (.and (column (.var 29) (.var 28) (.var 0))
      (LTF.D.Internal.Supply.edge (.var 29) (.var 28) (.var 27) (.var 30) (.var 0))))

private def chainBody : Form 34 :=
  adjacent (radix (.var 27) (.var 28)) (.var 30) (.var 0)
    (moved (.var 30) (.var 29) (.var 28) (.var 23) (.var 1) (.var 0))

/-- Every hidden field other than count is literally preserved. -/
theorem checkedShorter (η : Fin 33 → M) (i : M) (hi : le i (η 32))
    (h : sat η slots.checked) : sat (withCount η i) slots.checked := by
  have keep (p : Form 33) (hp : sat η p) (support : formAvoid 32 p = true) :
      sat (withCount η i) p :=
    (satAgree p 32 η (withCount η i) support (countAgree η i)).mp hp
  have raw := h
  simp only [Fields.checked,Fields.common,Fields.facts,sat_and] at raw ⊢
  refine ⟨⟨keep _ raw.1.1 (by decide),?_⟩,keep _ raw.2 (by decide)⟩
  have f := raw.1.2
  refine ⟨⟨f.1.1,lt_of_le_of_lt hi f.1.2.1,f.1.2.2⟩,?_⟩
  refine ⟨keep _ f.2.1 (by decide),?_⟩
  refine ⟨⟨keep _ f.2.2.1.1 (by decide),
    keep _ f.2.2.1.2.1 (by decide),keep _ f.2.2.1.2.2 (by decide)⟩,?_⟩
  refine ⟨keep _ f.2.2.2.1 (by decide),?_⟩
  refine ⟨keep _ f.2.2.2.2.1 (by decide),?_,?_⟩
  · have old : ∀ j, lt j (S (S (η 32))) → sat (ext j η) usableBody :=
      f.2.2.2.2.2.1
    change ∀ j, lt j (S (S i)) → sat (ext j (withCount η i)) usableBody
    intro j hj
    have bound : le (S (S i)) (S (S (η 32))) :=
      add_le_add_right (add_le_add_right hi (num 1)) (num 1)
    exact (satAgree usableBody 33 (ext j η) (ext j (withCount η i)) (by decide)
      (extAgree 32 η (withCount η i) (countAgree η i) j)).mp
        (old j (lt_of_lt_of_le hj bound))
  · have old : ∀ j, lt j (S (η 32)) → sat (ext j η) chainBody :=
      f.2.2.2.2.2.2
    change ∀ j, lt j (S i) → sat (ext j (withCount η i)) chainBody
    intro j hj
    have bound : le (S i) (S (η 32)) := add_le_add_right hi (num 1)
    exact (satAgree chainBody 33 (ext j η) (ext j (withCount η i)) (by decide)
      (extAgree 32 η (withCount η i) (countAgree η i) j)).mp
        (old j (lt_of_lt_of_le hj bound))

private theorem packFields (n k : Nat) :
    ∀ (p : Form (n+k)) (ρ : Fin n → M) (η : Fin (n+k) → M),
      sat η p → (∀ j, val η (raise n k j) = ρ j) → sat ρ (hide n k p) := by
  induction k with
  | zero =>
    intro p ρ η hp eq
    have same : η = ρ := funext fun j => eq j
    rw [← same]
    exact hp
  | succ k ih =>
    intro p ρ η hp eq
    rw [hide]
    let θ : Fin (n+k) → M := fun j => η j.succ
    have same : ext (η 0) θ = η := by
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    apply ih (.ex p) ρ θ ((sat_ex ..).mpr ⟨η 0,by rw [same]; exact hp⟩)
    intro j
    have h := eq j
    change val η (raise n k j).lift = ρ j at h
    rw [← same,val_lift] at h
    exact h

theorem trialShorter (ρ : Fin 3 → M) (r i k : M) (hi : le i k)
    (h : sat (ext r (ext k ρ)) I.datum.trial) :
    sat (ext r (ext i ρ)) I.datum.trial := by
  change sat (ext r (ext k ρ)) trial5 at h
  change sat (ext r (ext i ρ)) trial5
  rw [trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub,trial] at h ⊢
  obtain ⟨η,hη,eq⟩ := unpack 2 31 slots.checked _ h
  have hr : η 31 = r := eq 0
  have hk : η 32 = k := eq 1
  have short := checkedShorter η i (by rw [hk]; exact hi) hη
  apply packFields 2 31 slots.checked _ (withCount η i) short
  intro j
  refine Fin.cases ?_ (fun q => ?_) j
  · exact hr
  · have q0 : q = 0 := Fin.ext (by omega)
    subst q
    rfl

/-- The payload and its witness bound omit the trial's count slot. -/
theorem hitIndependent (ρ : Fin 3 → M) (r i k : M) :
    sat (ext r (ext i ρ)) I.datum.hit ↔ sat (ext r (ext k ρ)) I.datum.hit := by
  apply satAgree I.datum.hit 1 _ _ (by decide)
  intro j
  refine Fin.cases ?_ (fun q => ?_) j
  · intro _
    rfl
  · refine Fin.cases ?_ (fun _ => ?_) q
    · intro hj
      exact (hj rfl).elim
    · intro _
      rfl

theorem failedShorter (ρ : Fin 3 → M) (r i k : M) (hi : le i k)
    (h : sat (ext r (ext k ρ)) failed) :
    sat (ext r (ext i ρ)) failed := by
  obtain ⟨trial,miss⟩ := (sat_and ..).mp h
  exact (sat_and ..).mpr ⟨trialShorter ρ r i k hi trial,
    fun hit => miss ((hitIndependent ρ r i k).mp hit)⟩

/-- Arbitrarily large column heads are available at the exact count i,
by shortening a longer failing trial without altering its code. -/
theorem largeFailedAt (ρ : Fin 3 → M) (h : sat ρ I.datum.fails) (i z : M) :
    ∃ (r : M) (η : Fin 33 → M), sat (ext r (ext i ρ)) failed ∧ sat η slots.checked ∧
      η 31 = r ∧ η 32 = i ∧ lt z (η 23) := by
  let k := add z i
  obtain ⟨r,hf⟩ := LTF.SUPPLY.Numeric.failureAt ρ h k
  obtain ⟨η,hη,hr,hk,large⟩ := firstColumnLarge ρ r k hf
  have low : le i (η 32) := by rw [hk]; exact le_add_left z i
  refine ⟨r,withCount η i,failedShorter ρ r i k (le_add_left z i) hf,
    checkedShorter η i low hη,hr,rfl,?_⟩
  exact lt_of_le_of_lt (le_add_right z i) large

/-- A fixed numerical prefix can be used at each requested length,
with a single failing trial, a single pair of masks and every group. -/
theorem prefixAtLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (i z t m : M) (hb : ρ 2 = pair t m) (hz : Drops z t (ρ 1)) :
    ∃ r B p q, sat (ext r (ext i ρ)) failed ∧ Accurate B B p q ∧
      lt m B ∧ lt z B ∧ mark p m z ∧ ¬ mark q m z ∧
      ∀ rest j, sat (env ρ i r (pair B (pair p (pair q rest))) z j)
        (groups trialGroup) := by
  have accepted := ctx _ (.tail _ (.head _))
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp accepted).1
  obtain ⟨l,hl,_⟩ := (sat_shape ..).mp shape
  obtain ⟨r,η,hf,hη,hr,hi,large⟩ := largeFailedAt ρ (ctx _ (.head _)) i z
  have assembled : ∀ j, Assembled (ext z (ext r (ext i ρ))) t j :=
    F.Live.assembleDigits ρ r i z t l hl hz (fun _ _ v hv =>
      ⟨η,hη,hr,hi,lt_trans (entryBound hv) large⟩)
  obtain ⟨B,p,q,acc,hm,small,seen⟩ := F.Live.rootTable ρ z t m accepted hb hz
  refine ⟨r,B,p,q,hf,acc,hm,small,seen,
    F.Live.negativeRoot ρ r i z t m B p q hf hb hz assembled
      (F.Live.accurateChecked acc) hm small seen,?_⟩
  intro rest j
  exact F.Live.makeGroup trialGroup ρ i r _ z j t m hb (assembled j)
    (F.Live.masksOfAccurate ρ j z rest r i acc hm small seen hb)
    (F.Live.trialGroupAt ρ i r _ z j hf)

#print axioms checkedShorter
#print axioms trialShorter
#print axioms hitIndependent
#print axioms prefixAtLength
end LTF.SUPPLY.Numeric
