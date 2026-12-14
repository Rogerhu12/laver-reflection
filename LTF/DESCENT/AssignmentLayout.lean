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


open LTF.I.Translate.Internal (twoAt relationAt emptyAt botCode loc)

private theorem highStepNe (j : M) : high j ≠ high (S j) := by
  intro eq
  have id : j = S j := add_right_cancel eq
  have h := lt_succ_self j
  rw [← id] at h
  exact lt_irrefl _ h

/-- Both operand outputs are read in the final two-write environment.
The old arithmetic assignment is the same for both graph predicates. -/
theorem readTwoNumeric {a d e j p q v u : M} (r : M)
    (ha : Drops a d (num 0)) (he : w.NumericEnv k a e) (hj : le d j)
    (hp : (w.numericReading k).graph p a (high j) v)
    (hq : (w.numericReading k).graph q a (high (S j)) u) :
    w.reads (twoAt j p q r) e ↔
      w.reads r (w.put (w.put e (high j) (k.number v)) (high (S j)) (k.number u)) := by
  have hsj : le d (S j) := le_trans hj (le_of_lt (lt_succ_self j))
  have env (x y : X) : w.NumericEnv k a
      (w.put (w.put e (high j) x) (high (S j)) y) :=
    w.envHigh k ha (w.envHigh k ha he hj x) hsj y
  have first (x y : X) : w.reads p (w.put (w.put e (high j) x) (high (S j)) y) ↔
      x = k.number v := by
    rw [hp _ (env x y),w.other _ _ (highStepNe j),w.here]
  have second (x y : X) : w.reads q (w.put (w.put e (high j) x) (high (S j)) y) ↔
      y = k.number u := by
    rw [hq _ (env x y),w.here]
  simp only [twoAt,w.readInternalSome,w.readInternalBoth,first,second]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,rfl,rfl,h⟩

theorem claimRelationEq (C : w.NumberCopy k) (d a p q v u : M)
    (ha : Drops a d (num 0))
    (hp : (w.numericReading k).graph p a (high d) v)
    (hq : (w.numericReading k).graph q a (high (S d)) u) :
    (w.numericReading k).claim (relationAt 0 d p q) a (v = u) := by
  intro e he
  rw [relationAt,w.readTwoNumeric k _ ha he (le_refl _) hp hq]
  change w.reads (Binders.bin 0 (high d) (high (S d)))
    (w.put (w.put e (high d) (k.number v)) (high (S d)) (k.number u)) ↔ _
  rw [w.readEq,w.other _ _ (highStepNe d),w.here,w.here]
  exact ⟨fun h => C.injective _ _ h,fun h => congrArg k.number h⟩

theorem claimRelationMem (C : w.NumberCopy k) (d a p q v u : M)
    (ha : Drops a d (num 0))
    (hp : (w.numericReading k).graph p a (high d) v)
    (hq : (w.numericReading k).graph q a (high (S d)) u) :
    (w.numericReading k).claim (relationAt 1 d p q) a (lt v u) := by
  intro e he
  rw [relationAt,w.readTwoNumeric k _ ha he (le_refl _) hp hq,
    w.readMembership,w.other _ _ (highStepNe d),w.here,w.here]
  exact C.order _ _

theorem claimBottom (a : M) :
    (w.numericReading k).claim (botCode M) a False := by
  intro e _
  change w.holds (Repair.code (Choice.negCode (Code.each (num 0)
    (Code.equal (num 0) (num 0))))) e ↔ False
  rw [Repair.negOp,Repair.allOp,Repair.eqOp,w.negAt,w.allAt]
  simp only [w.eqAt,eq_self]
  exact ⟨fun h => h (fun _ => True.intro),False.elim⟩

private theorem scratchSmall (i : M) (n : Nat) (hn : n ≤ 2) :
    num n ≠ high i := by
  have hi : le (num 3 : M) (high i) := le_add_left i (num 3)
  have h23 : lt (num 2 : M) (num 3) := by
    rw [numeral 2]
    exact lt_succ_self _
  have h13 : lt (num 1 : M) (num 3) := by
    apply lt_trans ?_ h23
    rw [numeral 1]
    exact lt_succ_self _
  have h : lt (num n : M) (num 3) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · rw [numeral 2]
      exact zero_lt_succ _
    · exact h13
    · exact h23
  intro eq
  have bad := lt_of_lt_of_le h hi
  rw [← eq] at bad
  exact lt_irrefl _ bad

theorem graphZero (d j z a : M) (ha : Drops a d (num 0))
    (fresh : LTF.I.Translate.Internal.Fresh d j z) :
    (w.numericReading k).graph (emptyAt z) a z (num 0) := by
  intro e _
  obtain ⟨i,rfl,_,_⟩ := fresh
  change w.reads (loc 0 (high i) (num (B.emptyAt 0).code)) e ↔ _
  rw [w.readLoc 0 _ _ _ (scratchSmall i 0 (by decide)),reads,
    Repair.sameCode (wfNumeral _),w.standard,w.changeAt,B.holds_emptyAt]
  simp only [B.Fm.setAt,ite_true]
  constructor
  · intro h
    exact k.ext _ _ fun x => iff_of_false (h x) (k.first x)
  · intro h
    rw [h]
    exact k.first

#print axioms readTwoNumeric
#print axioms claimRelationEq
#print axioms claimRelationMem
#print axioms claimBottom
#print axioms graphZero


open LTF.I.Translate.Internal (Operation opAt)
open LTF.B.ArithGraph (Ternary AddGraph MulGraph PowGraph)

private theorem highStrictNe {i j : M} (h : lt i j) : high i ≠ high j := by
  intro eq
  have id : i = j := add_right_cancel eq
  subst j
  exact lt_irrefl _ h

theorem readLocalTwo (x y e : M) (f : B.Fm)
    (hx : num 0 ≠ x) (hy₀ : num 0 ≠ y) (hy₁ : num 1 ≠ y) :
    w.reads (loc 0 x (loc 1 y (num f.code))) e ↔
      B.Fm.Holds w.mem
        (B.Fm.setAt (B.Fm.setAt (w.env e) 0 (w.value e x)) 1 (w.value e y)) f := by
  rw [w.readLoc 0 x _ _ hx,w.readLoc 1 y _ _ hy₁]
  simp only [w.other _ _ (Ne.symm hy₀)]
  rw [reads,Repair.sameCode (wfNumeral _),w.standard]
  simp only [w.changeAt]

theorem graphSucc (d j z a p v : M) (ha : Drops a d (num 0))
    (fresh : LTF.I.Translate.Internal.Fresh d j z)
    (hp : (w.numericReading k).graph p a (high j) v) :
    (w.numericReading k).graph (LTF.I.Translate.Internal.succAt j z p) a z (S v) := by
  intro e he
  obtain ⟨i,rfl,di,ij⟩ := fresh
  have dj := le_trans di (le_of_lt ij)
  have first (x : X) : w.reads p (w.put e (high j) x) ↔ x = k.number v := by
    rw [hp _ (w.envHigh k ha he dj x),w.here]
  have next (x : X) :
      w.reads (loc 0 (high j) (loc 1 (high i) (num (B.succAt 0 1).code)))
        (w.put e (high j) x) ↔ G.Next w.mem x (w.value e (high i)) := by
    rw [w.readLocalTwo _ _ _ _ (scratchSmall j 0 (by decide))
      (scratchSmall i 0 (by decide)) (scratchSmall i 1 (by decide)),B.holds_succAt]
    change G.Next w.mem (w.value (w.put e (high j) x) (high j))
      (w.value (w.put e (high j) x) (high i)) ↔ _
    rw [w.here,w.other _ _ (highStrictNe ij)]
  simp only [LTF.I.Translate.Internal.succAt,w.readInternalSome,w.readInternalBoth,first,next]
  constructor
  · rintro ⟨_,rfl,h⟩
    exact k.ext _ _ fun x => (h x).trans (k.increase v x).symm
  · intro h
    refine ⟨_,rfl,?_⟩
    rw [h]
    exact k.increase v

/-- The arithmetic graph uses the old output and the two fresh operand
slots in one environment. Both operand writes preserve the old input. -/
theorem graphOperation (g : Ternary) (f : M → M → M) (R : X → X → X → Prop)
    (sem : ∀ s : Nat → X, B.Fm.Holds w.mem s (g (j := 3) 0 1 2).body ↔
      R (s 0) (s 1) (s 2))
    (law : ∀ i j x, R (k.number i) (k.number j) x ↔ x = k.number (f i j)) :
    Operation (w.numericReading k) g f := by
  intro d j z a p q v u ha fresh hp hq e he
  obtain ⟨i,rfl,di,ij⟩ := fresh
  have dj := le_trans di (le_of_lt ij)
  rw [opAt,w.readTwoNumeric k _ ha he dj hp hq]
  let E := w.put (w.put e (high j) (k.number v)) (high (S j)) (k.number u)
  change w.reads (loc 0 (high j) (loc 1 (high (S j))
    (loc 2 (high i) (num (g (j := 3) 0 1 2).body.code)))) E ↔ _
  rw [w.readLocalThree _ _ _ _ _
    (scratchSmall j 0 (by decide)) (scratchSmall (S j) 0 (by decide))
    (scratchSmall (S j) 1 (by decide)) (scratchSmall i 0 (by decide))
    (scratchSmall i 1 (by decide)) (scratchSmall i 2 (by decide)),sem]
  change R (w.value E (high j)) (w.value E (high (S j))) (w.value E (high i)) ↔ _
  have left : w.value E (high j) = k.number v := by
    unfold E
    rw [w.other _ _ (highStepNe j),w.here]
  have right : w.value E (high (S j)) = k.number u := w.here _ _ _
  have old : w.value E (high i) = w.value e (high i) := by
    unfold E
    rw [w.other _ _ (highStrictNe (lt_trans ij (lt_succ_self j))),
      w.other _ _ (highStrictNe ij)]
  rw [left,right,old,law]

theorem graphPlus (C : w.NumberCopy k) :
    Operation (w.numericReading k) B.ArithGraph.addition add :=
  w.graphOperation k _ _ (AddGraph w.mem)
    (fun _ => B.ArithGraph.holds_addition (m := 3) 0 1 2) C.addition

theorem graphTimes (C : w.NumberCopy k) :
    Operation (w.numericReading k) B.ArithGraph.multiplication mul :=
  w.graphOperation k _ _ (MulGraph w.mem)
    (fun _ => B.ArithGraph.holds_multiplication (m := 3) 0 1 2) C.multiplication

theorem graphPower (C : w.NumberCopy k) :
    Operation (w.numericReading k) B.ArithGraph.exponentiation pow :=
  w.graphOperation k _ _ (PowGraph w.mem)
    (fun _ => B.ArithGraph.holds_exponentiation (m := 3) 0 1 2) C.exponentiation

/-- The bounded Horn reading uses all of its actual local laws on this
single numeric layout. No unbounded-prefix law is asserted here. -/
theorem numericMatrixLaws (C : w.NumberCopy k) :
    BoundedReading.MatrixLaws (w.numericReading k) where
  var := fun l i _ z a v ha _ hv => w.graphVar k l i a z v ha hv
  zero := w.graphZero k
  succ := w.graphSucc k
  plus := w.graphPlus k C
  times := w.graphTimes k C
  power := w.graphPower k C
  eq := w.claimRelationEq k C
  mem := w.claimRelationMem k C
  imp := fun _ _ _ _ _ hp hq => w.claimImp k hp hq
  both := fun _ _ _ _ _ hp hq => w.claimBoth k hp hq
  bot := w.claimBottom k
  all := w.claimBoundAll k C
  ex := w.claimBoundEx k C

theorem numericHit (C : w.NumberCopy k) {t c p e : M}
    (row : LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p))
    (slots : w.NumericSlots k e t) (yes : w.reads p e) :
    LTF.I.Translate.PrefixPA.Accept t c (num 0) :=
  w.matrixFromSlots k (w.numericMatrixLaws k C) row slots yes

#print axioms graphSucc
#print axioms graphOperation
#print axioms numericMatrixLaws
#print axioms numericHit


/-- With no unbounded witness slots, the original matrix comparison
has no remaining numerical-range obligation. -/
theorem matrixAtZero (C : w.NumberCopy k) (c : M) :
    w.MatrixAt (num 0) c := by
  intro p e row _ yes
  exact w.numericHit k C row (fun i hi => (not_lt_zero i hi).elim) yes

/-- This is a local bound on the actual positive matrix tuple, not
a surjectivity requirement on all objects satisfying InOmega. -/
theorem matrixAtOfBounds (C : w.NumberCopy k) (t c : M)
    (bound : ∀ p e, LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p) → w.Words t e → w.reads p e →
      w.BoundedSlots k e t) : w.MatrixAt t c := by
  intro p e row words yes
  exact w.numericHit k C row ((w.numericSlots_iff_bounded C e t).mpr
    (bound p e row words yes)) yes

#print axioms matrixAtZero
#print axioms matrixAtOfBounds

#print axioms lengthUnique
#print axioms layoutExtend
#print axioms layoutTail
#print axioms layoutHead
#print axioms graphVar
#print axioms claimBoth
#print axioms claimImp
end LTF.DESCENT.World

namespace LTF.DESCENT
open LTF.A.Model LTF.TOP3.High
variable {M X : Type} [Ops M] [IsPA M]
variable {ρ : Fin 6 → M} {x t b c p e : M}

/-- At the *fixed* failed input, a positive matrix would have to use
an occupied slot outside every labelled numeral. This is not yet a
contradiction, because the represented omega has not been exhausted. -/
theorem ClosedInput.beyondCopy (a : ClosedInput ρ x t b c)
    (host : Host (core ρ)) (w : World M X) (k : w.NumberOps)
    (C : w.NumberCopy k)
    (row : LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p))
    (yes : w.reads p e) :
    ∃ i, lt i t ∧ ∀ n, ¬ w.mem (w.value e (add i (num 3))) (k.number n) := by
  apply w.missingSlot C
  intro slots
  exact a.noAccept host (w.numericHit k C row slots yes)

#print axioms ClosedInput.beyondCopy
end LTF.DESCENT


/-! The actual bottom cut already contains the natural witnesses.
Separating the external numeric copy as if it were an internal formula
would imply full omega coverage; this is a separate obligation, not a
consequence of PA definability of the digit graph. -/
namespace LTF.DESCENT.World
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

theorem omegaInside (k : w.NumberOps) {b x : X}
    (ind : G.InductiveSet w.mem b) (hx : InOmega w.mem x) : w.mem x b := by
  obtain ⟨⟨z,hz,hzero⟩,step⟩ := ind
  apply (w.omegaTest x).mp hx b
  · intro u hu
    have eq : u = z := k.ext _ _ (fun q => iff_of_false (hu q) (hzero q))
    rwa [eq]
  · intro u hu v hv
    obtain ⟨y,hy,hnext⟩ := step u hu
    have eq : v = y := k.ext _ _ (fun q => (hv q).trans (hnext q).symm)
    rwa [eq]

theorem omegaOfRepresentedLabels (a : Ambient w) (k : w.NumberOps) {b x : X}
    (ind : G.InductiveSet w.mem b)
    (rep : w.Represented (fun y => ∃ n, y = k.number n))
    (hx : InOmega w.mem x) : ∃ n, x = k.number n := by
  obtain ⟨v,hv⟩ := a.cut _ rep b
  have row : G.InductiveSet w.mem v := by
    refine ⟨⟨k.number (num 0), (hv _).mpr ⟨w.omegaInside k ind (k.natural _),_,rfl⟩,
      k.first⟩,?_⟩
    intro y hy
    obtain ⟨_,n,rfl⟩ := (hv y).mp hy
    exact ⟨k.number (S n), (hv _).mpr ⟨w.omegaInside k ind (k.natural _),_,rfl⟩,
      k.increase n⟩
  exact ((hv x).mp (w.omegaInside k row hx)).2

#print axioms omegaInside
#print axioms omegaOfRepresentedLabels
end LTF.DESCENT.World

namespace LTF.DESCENT.Prepared
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
open LTF.B.ArithGraph (InOmega)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}
  {C : Offset.System D ρ} {U : World M C.level.World}

/-- Use the same initial cut as Prepared.checked, rather than adding a
different interpretation for arithmetic witnesses. -/
theorem inductiveAtZero (data : Prepared C U) :
    ∃ b, C.Cut (num 0) b ∧ G.InductiveSet U.mem b := by
  obtain ⟨b,row⟩ := cutAtZero C
  obtain ⟨down,full⟩ := lowerCut C row
  have base : U.mem (U.read (num 1)) b := by
    rw [data.rel]
    exact (row _).mpr data.base
  have access := data.oldWitnesses row
  have a := ambient C U data.rel data.localTests
  have dwn : G.Closed U.mem b := by rw [data.rel]; exact down
  have sub : ∀ y, U.mem y b → ∀ z, G.Sub U.mem z y → U.mem z b := by
    rw [data.rel]
    exact full
  let c := U.initial b base access dwn sub
  exact ⟨b,row,c.inductiveRow a⟩

theorem omegaAtZero (data : Prepared C U) {x : C.level.World}
    (hx : InOmega U.mem x) : FromZero C x := by
  obtain ⟨b,row,ind⟩ := data.inductiveAtZero
  have a := ambient C U data.rel data.localTests
  have h := U.omegaInside a.numbers ind hx
  rw [data.rel] at h
  exact (row _).mp h

theorem zeroPrefix (data : Prepared C U) (c : M) : U.MatrixAt (num 0) c := by
  have a := ambient C U data.rel data.localTests
  exact U.matrixAtZero a.numbers (U.numberCopy a.numbers a.insert) c

#print axioms inductiveAtZero
#print axioms omegaAtZero
#print axioms zeroPrefix
end LTF.DESCENT.Prepared


namespace LTF.DESCENT.World
open LTF.A.Model
open LTF.B.ArithGraph (InOmega)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

/-- Even a test that agrees with the external label range only on
one inductive cut would cover every natural witness in that cut. -/
theorem omegaOfLocalLabels (a : Ambient w) (k : w.NumberOps) {b x : X}
    (ind : G.InductiveSet w.mem b) {P : X → Prop}
    (rep : w.Represented P)
    (localEq : ∀ y, w.mem y b → (P y ↔ ∃ n, y = k.number n))
    (hx : InOmega w.mem x) : ∃ n, x = k.number n := by
  obtain ⟨v,hv⟩ := a.cut _ rep b
  have includeLabel (n : M) : w.mem (k.number n) v := by
    have old := w.omegaInside k ind (k.natural n)
    exact (hv _).mpr ⟨old,(localEq _ old).mpr ⟨n,rfl⟩⟩
  have row : G.InductiveSet w.mem v := by
    refine ⟨⟨k.number (num 0),includeLabel _,k.first⟩,?_⟩
    intro y hy
    obtain ⟨old,test⟩ := (hv y).mp hy
    obtain ⟨n,rfl⟩ := (localEq y old).mp test
    exact ⟨k.number (S n),includeLabel _,k.increase n⟩
  obtain ⟨old,test⟩ := (hv x).mp (w.omegaInside k row hx)
  exact (localEq x old).mp test

/-- PA definability concerns raw names; it is not itself a test in
the represented set language. -/
theorem labelNameDef (k : w.NumberOps) :
    Definable (fun u => ∃ n, w.read u = k.number n) := by
  have eq (u : M) : (∃ n, w.read u = k.number n) ↔ ∃ n, w.Digit n u := by
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨v,hv⟩ := k.total n
      have same : w.read v = w.read u := (k.value hv).symm.trans hn.symm
      obtain ⟨a,b,st,h₀,h₁⟩ := hv
      exact ⟨n,a,b,st,by simpa only [same] using h₀,by simpa only [same] using h₁⟩
    · rintro ⟨n,h⟩
      exact ⟨n,(k.value h).symm⟩
  unfold Definable
  simp only [eq]
  apply dp_ex
  apply app₂ w.digitDef <;> apply dt_var

#print axioms omegaOfLocalLabels
#print axioms labelNameDef
end LTF.DESCENT.World

namespace LTF.DESCENT.Prepared
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
open LTF.TOP3.High
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}
  {C : Offset.System D ρ} {U : World M C.level.World}
  {σ : Fin 6 → M} {x t b c p e : M}

/-- A hypothetical positive matrix outside the numeric copy is already
a bottom-cut phenomenon. Lowering the stage alone does not fix it. -/
theorem positiveAtZero (data : Prepared C U) (input : ClosedInput σ x t b c)
    (host : Host (core σ)) (k : U.NumberOps) (copy : U.NumberCopy k)
    (row : LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p))
    (words : U.Words t e) (yes : U.reads p e) :
    ∃ i, lt i t ∧ FromZero C (U.value e (add i (num 3))) ∧
      ∀ n, ¬ U.mem (U.value e (add i (num 3))) (k.number n) := by
  obtain ⟨i,hi,miss⟩ := input.beyondCopy host U k copy row yes
  exact ⟨i,hi,data.omegaAtZero (words i hi),miss⟩

/-- At this same failed input, a positive matrix prevents even a
bottom-cut representation of the external numeric range. -/
theorem positiveNoLocalCopy (data : Prepared C U) (input : ClosedInput σ x t b c)
    (host : Host (core σ)) (k : U.NumberOps) (copy : U.NumberCopy k)
    (row : LTF.I.Translate.PAInd.Derived LTF.I.Translate.program
      (LTF.I.Translate.PAInd.matrixRow c t p))
    (words : U.Words t e) (yes : U.reads p e) :
    ¬ ∃ P, U.Represented P ∧ ∀ y, FromZero C y → (P y ↔ ∃ n, y = k.number n) := by
  rintro ⟨P,rep,localEq⟩
  obtain ⟨v,cut,ind⟩ := data.inductiveAtZero
  have a := ambient C U data.rel data.localTests
  have eq (y : C.level.World) (old : U.mem y v) :
      P y ↔ ∃ n, y = k.number n := by
    apply localEq y
    rw [data.rel] at old
    exact (cut y).mp old
  apply input.noAccept host
  apply U.numericHit k copy row _ yes
  intro i hi
  exact U.omegaOfLocalLabels a k ind rep eq (words i hi)

#print axioms positiveAtZero
#print axioms positiveNoLocalCopy
end LTF.DESCENT.Prepared


/-! Locate the precise existential binder at which a positive ordinary
block can no longer be opened with a labelled witness. This induction
uses only the fixed input and allows internally long prefixes. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) (k : w.NumberOps)

theorem numericSlotsDef : Definable₂ (w.NumericSlots k) := by
  have test (e d : M) : w.NumericSlots k e d ↔
      ∀ i, lt i d → ∃ n u, Diagonal.Lookup e (add i (num 3)) u ∧ w.Digit n u := by
    unfold NumericSlots
    simp only [← w.digitAtEq k]
    rfl
  unfold Definable₂
  simp only [test]
  apply dp_all
  apply dp_imp
  · apply dp_lt <;> apply dt_var
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (dt_var 3) (dt_add (dt_var 2) (dt_const _)) (dt_var 0)
  exact app₂ w.digitDef (dt_var 1) (dt_var 0)

theorem appendNumeric {d e n : M} (h : w.NumericSlots k e d) :
    w.NumericSlots k (w.put e (add d (num 3)) (k.number n)) (S d) := by
  intro i hi
  rcases lt_succ.mp hi with lo | rfl
  · have ne : add i (num 3) ≠ add d (num 3) := by
      intro eq
      have id := add_right_cancel eq
      subst d
      exact lt_irrefl _ lo
    rw [w.other _ _ ne]
    exact h _ lo
  exact ⟨n,w.here _ _ _⟩

/-- The child row and its wrapper are those of the original translation.
All earlier occupied slots have numeral labels, but no labelled value
at this exact next binder makes the residual body positive. -/
def PrefixBarrier (t c : M) : Prop :=
  ∃ j d q e, add (S j) d = t ∧ Binders.Prov j c (S d) q ∧
    w.NumericSlots k e d ∧ w.reads (Binders.wrapper d q) e ∧
    ∀ n, ¬ w.reads q (w.put e (add d (num 3)) (k.number n))

theorem prefixBarrier (C : w.NumberCopy k) {t c a u : M}
    (input : Binders.Prov t c (num 0) a) (ok : w.reads a u)
    (noHit : ¬ LTF.I.Translate.PrefixPA.Accept t c (num 0)) :
    w.PrefixBarrier k t c := by
  classical
  apply Classical.byContradiction
  intro no
  let P := fun j => ∀ d p e, add j d = t → Binders.Prov j c d p →
    w.reads p e → ¬ w.NumericSlots k e d
  have defP : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_eq
      · apply dt_add <;> apply dt_var
      apply dt_const
    apply dp_imp
    · apply app₄ provDef <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₂ w.readsDef <;> apply dt_var
    apply dp_not
    apply app₂ (w.numericSlotsDef k) <;> apply dt_var
  have start : P (num 0) := by
    intro d p e h row r slots
    rw [zero_add] at h
    subst d
    exact noHit (w.numericHit k C (zeroRow row) slots r)
  have step : ∀ j, P j → P (S j) := by
    intro j ih d p e h row r slots
    obtain ⟨q,m,rfl⟩ := Binders.invert row
    have witness : ∃ n, w.reads q (w.put e (add d (num 3)) (k.number n)) := by
      apply Classical.byContradiction
      intro none
      exact no ⟨j,d,q,e,h,m,slots,r,fun n yes => none ⟨n,yes⟩⟩
    obtain ⟨n,yes⟩ := witness
    apply ih (S d) q _ _ m yes (w.appendNumeric k slots)
    rwa [add_succ,← succ_add]
  exact induction_on t defP start step (num 0) a u (add_zero t) input ok
    (fun i hi => (not_lt_zero i hi).elim)

theorem PrefixBarrier.unlabelled {t c : M} (h : w.PrefixBarrier k t c) :
    ∃ j d q e x, add (S j) d = t ∧ Binders.Prov j c (S d) q ∧
      w.NumericSlots k e d ∧ LTF.B.ArithGraph.InOmega w.mem x ∧
      w.reads q (w.put e (add d (num 3)) x) ∧ ∀ n, x ≠ k.number n := by
  obtain ⟨j,d,q,e,eq,row,slots,yes,none⟩ := h
  obtain ⟨x,hx,read⟩ := (w.readWrapper _ _ _).mp yes
  refine ⟨j,d,q,e,x,eq,row,slots,hx,read,?_⟩
  intro n same
  exact none n (same ▸ read)

#print axioms numericSlotsDef
#print axioms appendNumeric
#print axioms prefixBarrier
#print axioms PrefixBarrier.unlabelled
end LTF.DESCENT.World

namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3.High
variable {M X : Type} [Ops M] [IsPA M]
variable {ρ : Fin 6 → M} {x t b c q e : M}

theorem ClosedInput.prefixBarrier (a : ClosedInput ρ x t b c)
    (host : Host (core ρ)) (g : Given (tail ρ) x q)
    (w : World M X) (k : w.NumberOps) (C : w.NumberCopy k)
    (yes : w.reads q e) : w.PrefixBarrier k t c :=
  w.prefixBarrier k C (Binders.peel t c q (a.ordinary host g)) yes (a.noAccept host)

#print axioms ClosedInput.prefixBarrier
end LTF.DESCENT


namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) (k : w.NumberOps)

/-- The same barrier is negative on every internal labelled interval.
No bound on the external omega and no choice of a fresh input is used. -/
theorem PrefixBarrier.boundedNegative (C : w.NumberCopy k) {t c : M}
    (h : w.PrefixBarrier k t c) :
    ∃ j d q e, add (S j) d = t ∧ Binders.Prov j c (S d) q ∧
      w.NumericSlots k e d ∧ w.reads (Binders.wrapper d q) e ∧
      ∀ B x, w.mem x (k.number B) →
        ¬ w.reads q (w.put e (add d (num 3)) x) := by
  obtain ⟨j,d,q,e,eq,row,slots,yes,none⟩ := h
  refine ⟨j,d,q,e,eq,row,slots,yes,?_⟩
  intro B x small
  obtain ⟨i,_,rfl⟩ := (C.members B x).mp small
  exact none i

#print axioms PrefixBarrier.boundedNegative
end LTF.DESCENT.World

namespace LTF.DESCENT.Prepared
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
variable {M : Type} [Ops M] [IsPA M] {σ : Fin 6 → M} {z q m s : M}
  {D : Display} {C : Offset.System D (ext m (ext s σ))}
  {U : World M C.level.World}

/-- The actual failed host supplies the positive block. If Prepared and
the conditional top test are realized, an exact one-place obstruction
follows, rather than a separate assumption of positive matrix truth. -/
theorem failedTrialBarrier (data : Prepared C U)
    (need : Need σ z q) (index : AtIndex (σ 3) (cell z q) m s)
    (rank : Uses (σ 3) m → TopTests C) :
    ∃ x t b c a, ClosedInput σ x t b c ∧ Given (tail σ) x a ∧
      U.PrefixBarrier (ambient C U data.rel data.localTests).numbers t c := by
  have ctx : SatCtx σ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => need.1 _ (.tail _ (.tail _ h))
  obtain ⟨x,a,g,ok⟩ := acceptedOutput σ ctx
  obtain ⟨t,b,c,input⟩ := g.split
  have A := ambient C U data.rel data.localTests
  have yes : U.reads a (num 0) := data.checked index.bound.1 index.bound.2 rank ok
  exact ⟨x,t,b,c,a,input,g,
    input.prefixBarrier (hostHere ctx) g U A.numbers
      (U.numberCopy A.numbers A.insert) yes⟩

/-- Even the one-place obstruction is already at the actual bottom cut.
Every earlier occupied slot, and a positive but unlabelled choice at
the next slot, belong to that cut. -/
theorem barrierAtZero (data : Prepared C U) (k : U.NumberOps) {t c : M}
    (barrier : U.PrefixBarrier k t c) :
    ∃ j d p e x, add (S j) d = t ∧ Binders.Prov j c (S d) p ∧
      U.NumericSlots k e d ∧ (∀ i, lt i d → FromZero C (U.value e (add i (num 3)))) ∧
      FromZero C x ∧ U.reads p (U.put e (add d (num 3)) x) ∧
      (∀ n, ¬ U.reads p (U.put e (add d (num 3)) (k.number n))) := by
  obtain ⟨j,d,p,e,eq,row,slots,yes,none⟩ := barrier
  obtain ⟨x,hx,read⟩ := (U.readWrapper _ _ _).mp yes
  refine ⟨j,d,p,e,x,eq,row,slots,?_,data.omegaAtZero hx,read,none⟩
  intro i hi
  obtain ⟨n,hn⟩ := slots i hi
  rw [hn]
  exact data.omegaAtZero (k.natural n)

#print axioms failedTrialBarrier
#print axioms barrierAtZero
end LTF.DESCENT.Prepared
