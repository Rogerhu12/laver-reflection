import LTF.DESCENT.ReadLayout

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.RULES.LongTrial.Number
open LTF.TOPQUOT (Table Kit)
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.H6
open LTF.I.Translate.Internal (twoAt relationAt emptyAt botCode loc)
variable (w : World M X)

def Graph (p a d z v : M) := ∀ e, Layout w a d e → (w.reads p e ↔ w.value e z = w.read v)
def Claim (p a d : M) (P : Prop) := ∀ e, Layout w a d e → (w.reads p e ↔ P)

private theorem highStepNe (j : M) : high j ≠ high (S j) := by
  intro eq
  have id : j = S j := add_right_cancel eq
  have h := lt_succ_self j
  rw [← id] at h
  exact lt_irrefl _ h

/-- Both operand outputs are read in the final two-write environment.
The old arithmetic assignment is the same for both graph predicates. -/
theorem readTwo {a d e j p q v u : M} (r : M)
    (he : Layout w a d e) (hj : le d j)
    (hp : Graph w p a d (high j) v)
    (hq : Graph w q a d (high (S j)) u) :
    w.reads (twoAt j p q r) e ↔
      w.reads r (w.put (w.put e (high j) (w.read v)) (high (S j)) (w.read u)) := by
  have hsj : le d (S j) := le_trans hj (le_of_lt (lt_succ_self j))
  have env (x y : X) : Layout w a d
      (w.put (w.put e (high j) x) (high (S j)) y) :=
    up w (up w he hj x) hsj y
  have first (x y : X) : w.reads p (w.put (w.put e (high j) x) (high (S j)) y) ↔
      x = w.read v := by
    rw [hp _ (env x y),w.other _ _ (highStepNe j),w.here]
  have second (x y : X) : w.reads q (w.put (w.put e (high j) x) (high (S j)) y) ↔
      y = w.read u := by
    rw [hq _ (env x y),w.here]
  simp only [twoAt,w.readInternalSome,w.readInternalBoth,first,second]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,rfl,rfl,h⟩

theorem claimRelationEq (d a p q v u : M)
    (hp : Graph w p a d (high d) v)
    (hq : Graph w q a d (high (S d)) u) :
    Claim w (relationAt 0 d p q) a d (w.read v = w.read u) := by
  intro e he
  rw [relationAt,readTwo w _ he (le_refl _) hp hq]
  change w.reads (Binders.bin 0 (high d) (high (S d)))
    (w.put (w.put e (high d) (w.read v)) (high (S d)) (w.read u)) ↔ _
  rw [w.readEq,w.other _ _ (highStepNe d),w.here,w.here]

theorem claimRelationMem (d a p q v u : M)
    (hp : Graph w p a d (high d) v)
    (hq : Graph w q a d (high (S d)) u) :
    Claim w (relationAt 1 d p q) a d (w.mem (w.read v) (w.read u)) := by
  intro e he
  rw [relationAt,readTwo w _ he (le_refl _) hp hq,
    w.readMembership,w.other _ _ (highStepNe d),w.here,w.here]

theorem claimBottom (a d : M) :
    Claim w (botCode M) a d False := by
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

theorem graphZero (E : Ambient w) {d j z a t : M} (emp : G.EmptyAt w.mem (w.read t))
    (fresh : LTF.I.Translate.Internal.Fresh d j z) :
    Graph w (emptyAt z) a d z t := by
  intro e _
  obtain ⟨i,rfl,_,_⟩ := fresh
  change w.reads (loc 0 (high i) (num (B.emptyAt 0).code)) e ↔ _
  rw [w.readLoc 0 _ _ _ (scratchSmall i 0 (by decide)),World.reads,
    Repair.sameCode (wfNumeral _),w.standard,w.changeAt,B.holds_emptyAt]
  simp only [B.Fm.setAt,ite_true]
  constructor
  · intro h
    exact E.ext _ _ fun x => iff_of_false (h x) (emp x)
  · intro h
    rw [h]
    exact emp

#print axioms readTwo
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

theorem graphSucc (E : Ambient w) {d j z a p v t : M}
    (inc : G.Next w.mem (w.read v) (w.read t))
    (fresh : LTF.I.Translate.Internal.Fresh d j z)
    (hp : Graph w p a d (high j) v) :
    Graph w (LTF.I.Translate.Internal.succAt j z p) a d z t := by
  intro e he
  obtain ⟨i,rfl,di,ij⟩ := fresh
  have dj := le_trans di (le_of_lt ij)
  have first (x : X) : w.reads p (w.put e (high j) x) ↔ x = w.read v := by
    rw [hp _ (up w he dj x),w.here]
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
    exact E.ext _ _ fun x => (h x).trans (inc x).symm
  · intro h
    refine ⟨_,rfl,?_⟩
    rw [h]
    exact inc

/-- The arithmetic graph uses the old output and the two fresh operand
slots in one environment. Both operand writes preserve the old input. -/
theorem graphOperation (g : Ternary) (R : X → X → X → Prop)
    (sem : ∀ s : Nat → X, B.Fm.Holds w.mem s (g (j := 3) 0 1 2).body ↔
      R (s 0) (s 1) (s 2))
    {d j z a p q v u t : M}
    (law : ∀ x, R (w.read v) (w.read u) x ↔ x = w.read t)
    (fresh : LTF.I.Translate.Internal.Fresh d j z)
    (hp : Graph w p a d (high j) v) (hq : Graph w q a d (high (S j)) u) :
    Graph w (opAt g j z p q) a d z t := by
  intro e he
  obtain ⟨i,rfl,di,ij⟩ := fresh
  have dj := le_trans di (le_of_lt ij)
  rw [opAt,readTwo w _ he dj hp hq]
  let E := w.put (w.put e (high j) (w.read v)) (high (S j)) (w.read u)
  change w.reads (loc 0 (high j) (loc 1 (high (S j))
    (loc 2 (high i) (num (g (j := 3) 0 1 2).body.code)))) E ↔ _
  rw [w.readLocalThree _ _ _ _ _
    (scratchSmall j 0 (by decide)) (scratchSmall (S j) 0 (by decide))
    (scratchSmall (S j) 1 (by decide)) (scratchSmall i 0 (by decide))
    (scratchSmall i 1 (by decide)) (scratchSmall i 2 (by decide)),sem]
  change R (w.value E (high j)) (w.value E (high (S j))) (w.value E (high i)) ↔ _
  have left : w.value E (high j) = w.read v := by
    unfold E
    rw [w.other _ _ (highStepNe j),w.here]
  have right : w.value E (high (S j)) = w.read u := w.here _ _ _
  have old : w.value E (high i) = w.value e (high i) := by
    unfold E
    rw [w.other _ _ (highStrictNe (lt_trans ij (lt_succ_self j))),
      w.other _ _ (highStrictNe ij)]
  rw [left,right,old,law]


#print axioms graphSucc
#print axioms graphOperation
end LTF.DESCENT.Readout
