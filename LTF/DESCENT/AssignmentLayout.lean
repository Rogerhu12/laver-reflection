import LTF.DESCENT.NumberComparison

/-! The arithmetic assignment and the set-language environment are
kept distinct. Exact length and the high-slot layout are preserved
under the two operations needed by the bounded matrix rules. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M]

theorem lengthUnique {a d l : M} (h : Drops a d (num 0)) (r : Drops a l (num 0)) :
    d = l := by
  let P := fun (j : M) => ∀ a l : M, Drops a j (num 0) → Drops a l (num 0) → j = l
  have dp : Definable P := by
    have dd : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
      unfold Definable₄ Drops DropClosed mark bit pair S
      definable
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact app₄ dd (dt_var 1) (dt_var 2) (dt_const _) (dt_const (num 0))
    apply dp_imp
    · exact app₄ dd (dt_var 1) (dt_var 0) (dt_const _) (dt_const (num 0))
    exact dp_eq (dt_var 2) (dt_var 0)
  have start : P (num 0) := by
    intro a l h r
    have bound := drops_budget r
    rw [add_zero,← drops_zero.mp h] at bound
    rcases bound with low|eq
    · exact (not_lt_zero _ low).elim
    · exact eq.symm
  have step (j : M) (ih : P j) : P (S j) := by
    intro a l h r
    obtain ⟨x,b,_,hb⟩ := get_of_drop h (zero_lt_succ j)
    have e := drops_zero.mp hb
    rw [← e] at h r
    rcases zero_or_succ l with rfl|⟨v,rfl⟩
    · have pos := pair_pos x b
      rw [← drops_zero.mp r] at pos
      exact (not_lt_zero _ pos).elim
    · exact congrArg S (ih _ _ (drops_cons_iff.mp h) (drops_cons_iff.mp r))
  exact induction_on d dp start step a l h r

variable (w : World M X) (k : w.NumberOps)

def Layout (a d e : M) : Prop :=
  ∀ i l n, add l (S i) = d → Gets a i n → w.value e (high l) = k.number n

theorem layoutOfPack {a d e : M} (h : w.PackedDigits e d a) : w.Layout k a d e :=
  fun _ _ _ level read => PackedDigits.slot w h k level read

theorem layoutOutside {a d e z : M} {x : X} (h : w.Layout k a d e)
    (out : ∀ l, lt l d → high l ≠ z) :
    w.Layout k a d (w.put e z x) := by
  intro i l n level read
  have lo : lt l d := by
    rw [← level]
    exact lt_add_of_pos_right l (zero_lt_succ i)
  rw [w.other _ _ (out l lo)]
  exact h i l n level read

theorem layoutExtend {a d e n : M} (h : w.Layout k a d e)
    (ha : Drops a d (num 0)) :
    w.Layout k (pair n a) (S d) (w.put e (high d) (k.number n)) := by
  intro i l v eq read
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [add_succ,add_zero] at eq
    have same := succ_inj eq
    subst l
    rw [gets_unique read (gets_first n a)]
    exact w.here _ _ _
  · rw [add_succ] at eq
    have level := succ_inj eq
    have il : lt i d := by
      rw [← level]
      exact lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i))
    obtain ⟨v',hv'⟩ := get_of_drop ha il
    rw [gets_unique read (gets_next n hv')]
    have lo : lt l d := by
      rw [← level]
      exact lt_add_of_pos_right l (zero_lt_succ i)
    have ne : high l ≠ high d := by
      intro eq
      have same : l = d := add_right_cancel eq
      rw [same] at lo
      exact lt_irrefl _ lo
    rw [w.other _ _ ne]
    exact h i l v' level hv'

theorem layoutTail {a d e n : M} (h : w.Layout k (pair n a) (S d) e) :
    w.Layout k a d e := by
  intro i l v level read
  apply h (S i) l v _ (gets_next n read)
  rw [add_succ,level]

theorem layoutHead {a d e n : M} (h : w.Layout k (pair n a) (S d) e) :
    w.value e (high d) = k.number n := by
  apply h (num 0) d n _ (gets_first n a)
  rw [add_succ,add_zero]

/-- The exact source assignment fixes the occupied high slots, but
places no condition on scratch slots or unused names. -/
def NumericEnv (a e : M) : Prop :=
  ∃ d, Drops a d (num 0) ∧ w.Layout k a d e

def numericReading : LTF.I.Translate.Internal.Reading M where
  graph p a z v := ∀ e, w.NumericEnv k a e → (w.reads p e ↔ w.value e z = k.number v)
  claim p a P := ∀ e, w.NumericEnv k a e → (w.reads p e ↔ P)
  closed p := w.reads p (num 0)

theorem envAt {a d e : M} (h : Drops a d (num 0)) (g : w.NumericEnv k a e) :
    w.Layout k a d e := by
  obtain ⟨j,hj,hg⟩ := g
  rw [lengthUnique h hj]
  exact hg

open LTF.I.Translate.Internal (bin conj)

theorem graphVar (l i a z v : M) (ha : Drops a (add l (S i)) (num 0))
    (hv : Gets a i v) :
    (w.numericReading k).graph (bin 0 (high l) z) a z v := by
  intro e h
  change w.reads (Binders.bin 0 (high l) z) e ↔ _
  rw [w.readEq,(w.envAt k ha h) i l v rfl hv]
  exact eq_comm

theorem claimBoth {p q a : M} {P Q : Prop}
    (hp : (w.numericReading k).claim p a P) (hq : (w.numericReading k).claim q a Q) :
    (w.numericReading k).claim (conj p q) a (P ∧ Q) := by
  intro e h
  change w.reads (Binders.conj p q) e ↔ _
  rw [w.readAnd,hp e h,hq e h]

theorem claimImp {p q a : M} {P Q : Prop}
    (hp : (w.numericReading k).claim p a P) (hq : (w.numericReading k).claim q a Q) :
    (w.numericReading k).claim (bin 3 p q) a (P → Q) := by
  intro e h
  change w.holds (Repair.code (Code.arrow p q)) e ↔ _
  rw [Repair.impOp,w.impAt]
  exact imp_congr (hp e h) (hq e h)


/-- The comparison with a numeral is definable at arbitrary slots,
including scratch names. No range assumption on the ambient omega. -/
def SlotNumber (e z n : M) : Prop :=
  ∃ u, Diagonal.Lookup e z u ∧ w.Digit n u

theorem slotNumberDef : Definable₄ (fun e z n (_ : M) => w.SlotNumber e z n) := by
  unfold Definable₄ SlotNumber
  apply dp_ex
  exact dp_and (Assignment.dpLookup (dt_var 1) (dt_var 2) (dt_var 0))
    (app₂ w.digitDef (dt_var 3) (dt_var 0))

theorem slotNumberEq (e z n : M) :
    w.SlotNumber e z n ↔ w.value e z = k.number n := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact (w.ofLookup hu).trans (k.value h).symm
  · intro eq
    obtain ⟨u,hu⟩ := Diagonal.existsLookup e z
    obtain ⟨v,hv⟩ := k.total n
    have same : w.read u = w.read v :=
      (w.ofLookup hu).symm.trans (eq.trans (k.value hv))
    obtain ⟨a,b,st,h₀,h₁⟩ := hv
    exact ⟨u,hu,a,b,st,by simpa only [same] using h₀,by simpa only [same] using h₁⟩

private theorem dropDefined : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
  unfold Definable₄ Drops DropClosed mark bit pair S
  definable

private theorem getsDefined : Definable₄ (fun x y z (_ : M) => Gets x y z) := by
  unfold Definable₄ Gets Drops DropClosed mark bit pair S
  definable

theorem layoutDef : Definable₄ (fun a d e (_ : M) => w.Layout k a d e) := by
  unfold Definable₄ Layout
  simp only [← w.slotNumberEq k]
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · unfold S
    definable
  apply dp_imp
  · exact app₄ getsDefined (dt_var 3) (dt_var 2) (dt_var 0) (dt_const (num 0))
  exact app₄ w.slotNumberDef (dt_var 5) (dt_add (dt_var 1) (dt_const (num 3)))
    (dt_var 0) (dt_const (num 0))

theorem numericEnvDef : Definable₂ (w.NumericEnv k) := by
  unfold Definable₂ NumericEnv
  apply dp_ex
  exact dp_and
    (app₄ dropDefined (dt_var 1) (dt_var 0) (dt_const (num 0)) (dt_const (num 0)))
    (app₄ (w.layoutDef k) (dt_var 1) (dt_var 0) (dt_var 2) (dt_const (num 0)))

theorem numericCoded : LTF.I.Translate.Internal.Coded (w.numericReading k) := by
  constructor
  · unfold Definable₄ numericReading
    simp only [← w.slotNumberEq k]
    apply dp_all
    apply dp_imp
    · exact app₂ (w.numericEnvDef k) (dt_var 2) (dt_var 0)
    exact dp_iff (app₂ w.readsDef (dt_var 1) (dt_var 0))
      (app₄ w.slotNumberDef (dt_var 0) (dt_var 3) (dt_var 4) (dt_const (num 0)))
  · unfold Definable₂ numericReading
    simp only [iff_true]
    apply dp_all
    exact dp_imp (app₂ (w.numericEnvDef k) (dt_var 2) (dt_var 0))
      (app₂ w.readsDef (dt_var 1) (dt_var 0))
  · unfold Definable₂ numericReading
    simp only [iff_false]
    apply dp_all
    exact dp_imp (app₂ (w.numericEnvDef k) (dt_var 2) (dt_var 0))
      (dp_not (app₂ w.readsDef (dt_var 1) (dt_var 0)))
  · change Definable (fun p => w.reads p (num 0))
    unfold Definable
    exact app₂ w.readsDef (dt_var 0) (dt_const (num 0))

/-- On the actual tuple, bounded Horn interpretation gives acceptance
when the occupied slots admit numerical labels. The extra condition
is explicit: Words alone is not used as a range assertion. -/
theorem matrixFromSlots (laws : BoundedReading.MatrixLaws (w.numericReading k))
    {t c p e : M}
    (row : LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p))
    (slots : w.NumericSlots k e t) (yes : w.reads p e) :
    LTF.I.Translate.PrefixPA.Accept t c (num 0) := by
  obtain ⟨a,ha,hLayout⟩ := w.packValues k slots
  have h := BoundedReading.matrix laws (w.numericCoded k) row a ha
  have trueAt := (h.2 e ⟨t,ha,hLayout⟩).mp yes
  exact ⟨a,ha,trueAt⟩

#print axioms slotNumberEq
#print axioms layoutDef
#print axioms numericCoded
#print axioms matrixFromSlots


open LTF.I.Translate.Internal (someAt guardAt exAt)
open LTF.B.ArithGraph (InOmega)

/-- Bound and temporary slots do not overwrite the occupied input. -/
theorem envHigh {a d e j : M} (ha : Drops a d (num 0))
    (h : w.NumericEnv k a e) (hj : le d j) (x : X) :
    w.NumericEnv k a (w.put e (high j) x) := by
  refine ⟨d,ha,w.layoutOutside k (w.envAt k ha h) ?_⟩
  intro l hl eq
  have id : l = j := add_right_cancel eq
  subst l
  exact (lt_irrefl _ (lt_of_lt_of_le hl hj))

theorem extendEnv {a d e : M} (ha : Drops a d (num 0))
    (h : w.NumericEnv k a e) (i : M) :
    w.NumericEnv k (pair i a) (w.put e (high d) (k.number i)) :=
  ⟨S d,drops_next i ha,w.layoutExtend k (w.envAt k ha h) ha⟩

theorem readInternalSome (i p e : M) :
    w.reads (LTF.I.Translate.Internal.someAt i p) e ↔ ∃ x, w.reads p (w.put e i x) :=
  w.readEx i p e

theorem readInternalBoth (p q e : M) :
    w.reads (conj p q) e ↔ w.reads p e ∧ w.reads q e :=
  w.readAnd p q e

theorem readInternalAll (i p e : M) :
    w.reads (bin 4 i p) e ↔ ∀ x, w.reads p (w.put e i x) := by
  change w.holds (Repair.code (Code.each i p)) e ↔ _
  rw [Repair.allOp,w.allAt]
  rfl

theorem readInternalImp (p q e : M) :
    w.reads (bin 3 p q) e ↔ (w.reads p e → w.reads q e) := by
  change w.holds (Repair.code (Code.arrow p q)) e ↔ _
  rw [Repair.impOp,w.impAt]
  rfl

theorem readMembership (i j e : M) :
    w.reads (bin 1 i j) e ↔ w.mem (w.value e i) (w.value e j) := by
  change w.holds (Repair.code (Code.member i j)) e ↔ _
  rw [Repair.memOp,w.memAt]

/-- The bounded guard recovers an actual ambient PA index. This uses
exhaustive membership in a labelled numeral, not exhaustive omega. -/
theorem readBoundGuard (C : w.NumberCopy k) (d e v : M) (x : X)
    (hb : w.value e (high (S d)) = k.number v) :
    w.reads (guardAt d) (w.put e (high d) x) ↔
      ∃ i, lt i v ∧ x = k.number i := by
  have ne : high (S d) ≠ high d := by
    intro eq
    have id : S d = d := add_right_cancel eq
    have h := lt_succ_self d
    rw [id] at h
    exact lt_irrefl _ h
  change w.reads (Binders.conj (Binders.natGuard (add d (num 3)))
    (Binders.bin 1 (high d) (high (S d)))) (w.put e (high d) x) ↔ _
  rw [w.readAnd,w.readNat]
  change (InOmega w.mem (w.value (w.put e (high d) x) (high d)) ∧
    w.reads (bin 1 (high d) (high (S d))) (w.put e (high d) x)) ↔ _
  rw [w.readMembership,w.here,w.other _ _ ne,hb]
  constructor
  · rintro ⟨_,h⟩
    exact (C.members _ _).mp h
  · rintro ⟨i,hi,rfl⟩
    exact ⟨k.natural i,(C.members _ _).mpr ⟨i,hi,rfl⟩⟩

theorem claimBoundAll (C : w.NumberCopy k) (d p q a v : M) (P : M → Prop)
    (ha : Drops a d (num 0))
    (hp : (w.numericReading k).graph p a (high (S d)) v)
    (hq : ∀ i, (w.numericReading k).claim q (pair i a) (P i)) :
    (w.numericReading k).claim (LTF.I.Translate.Internal.allAt d p q) a (∀ i, lt i v → P i) := by
  intro e he
  have main (x : X) : w.reads p (w.put e (high (S d)) x) ↔ x = k.number v := by
    rw [hp _ (w.envHigh k ha he (le_of_lt (lt_succ_self d)) x),w.here]
  let u := w.put e (high (S d)) (k.number v)
  have base : w.NumericEnv k a u := w.envHigh k ha he (le_of_lt (lt_succ_self d)) _
  have bound : w.value u (high (S d)) = k.number v := w.here _ _ _
  simp only [LTF.I.Translate.Internal.allAt,w.readInternalSome,w.readInternalBoth,
    w.readInternalAll,w.readInternalImp,main]
  constructor
  · rintro ⟨_,rfl,h⟩ i hi
    have g := (w.readBoundGuard k C d u v (k.number i) bound).mpr ⟨i,hi,rfl⟩
    exact (hq i _ (w.extendEnv k ha base i)).mp (h _ g)
  · intro h
    refine ⟨_,rfl,?_⟩
    intro x g
    obtain ⟨i,hi,rfl⟩ := (w.readBoundGuard k C d u v x bound).mp g
    exact (hq i _ (w.extendEnv k ha base i)).mpr (h i hi)

theorem claimBoundEx (C : w.NumberCopy k) (d p q a v : M) (P : M → Prop)
    (ha : Drops a d (num 0))
    (hp : (w.numericReading k).graph p a (high (S d)) v)
    (hq : ∀ i, (w.numericReading k).claim q (pair i a) (P i)) :
    (w.numericReading k).claim (exAt d p q) a (∃ i, lt i v ∧ P i) := by
  intro e he
  have main (x : X) : w.reads p (w.put e (high (S d)) x) ↔ x = k.number v := by
    rw [hp _ (w.envHigh k ha he (le_of_lt (lt_succ_self d)) x),w.here]
  let u := w.put e (high (S d)) (k.number v)
  have base : w.NumericEnv k a u := w.envHigh k ha he (le_of_lt (lt_succ_self d)) _
  have bound : w.value u (high (S d)) = k.number v := w.here _ _ _
  simp only [exAt,w.readInternalSome,w.readInternalBoth,main]
  constructor
  · rintro ⟨_,rfl,x,g,h⟩
    obtain ⟨i,hi,rfl⟩ := (w.readBoundGuard k C d u v x bound).mp g
    exact ⟨i,hi,(hq i _ (w.extendEnv k ha base i)).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,rfl,k.number i,
      (w.readBoundGuard k C d u v (k.number i) bound).mpr ⟨i,hi,rfl⟩,
      (hq i _ (w.extendEnv k ha base i)).mpr h⟩

#print axioms envHigh
#print axioms extendEnv
#print axioms readBoundGuard
#print axioms claimBoundAll
#print axioms claimBoundEx

#print axioms lengthUnique
#print axioms layoutExtend
#print axioms layoutTail
#print axioms layoutHead
#print axioms graphVar
#print axioms claimBoth
#print axioms claimImp
end LTF.DESCENT.World
