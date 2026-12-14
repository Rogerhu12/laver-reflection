import LTF.I.InternalReading
import LTF.I.HornUnpack

/-! Constructor separation for outputs of the ordinary translator.
All fields below belong to an arbitrary PA model. Only the three
fixed arithmetic templates are compared as finite syntax. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate.Internal

inductive Op where
  | plus | times | power
  deriving DecidableEq

def Op.tag : Op → Nat
  | .plus => 3
  | .times => 4
  | .power => 5

def Op.template : Op → B.Fm
  | .plus => (B.ArithGraph.addition (j := 3) 0 1 2).body
  | .times => (B.ArithGraph.multiplication (j := 3) 0 1 2).body
  | .power => (B.ArithGraph.exponentiation (j := 3) 0 1 2).body

private theorem plus_ne_times :
    Op.plus.template ≠ Op.times.template := by decide +kernel
private theorem plus_ne_power :
    Op.plus.template ≠ Op.power.template := by decide +kernel
private theorem times_ne_power :
    Op.times.template ≠ Op.power.template := by decide +kernel

variable {M : Type} [Ops M]

def operation (o : Op) (j z p q : M) : M :=
  twoAt j p q (loc 0 (high j) (loc 1 (high (S j)) (loc 2 z (num o.template.code))))

variable [IsPA M]

theorem tagClash {i j : Nat} (ne : i ≠ j) {a b : M}
    (h : pair (num i) a = pair (num j) b) : False :=
  ne (num_inj.mp (pair_inj h).1)

theorem unaryInj {k : Nat} {p q : M} (h : unary k p = unary k q) : p = q :=
  (pair_inj (pair_inj h).2).1

theorem binInj {k : Nat} {a b c d : M} (h : bin k a b = bin k c d) :
    a = c ∧ b = d := by
  have e := pair_inj (pair_inj h).2
  exact ⟨e.1,(pair_inj e.2).1⟩

theorem someInj {i j p q : M} (h : someAt i p = someAt j q) :
    i = j ∧ p = q := by
  have e := binInj (unaryInj (k := 2) h)
  exact ⟨e.1,unaryInj e.2⟩

theorem conjInj {a b c d : M} (h : conj a b = conj c d) :
    a = c ∧ b = d := by
  have e := binInj (unaryInj (k := 2) h)
  exact ⟨e.1,unaryInj e.2⟩

theorem locInj {i : Nat} {x y p q : M} (h : loc i x p = loc i y q) :
    x = y ∧ p = q := by
  have e := conjInj (someInj h).2
  exact ⟨(binInj e.1).2,e.2⟩

theorem twoInj {j p q r u v w : M} (h : twoAt j p q r = twoAt j u v w) :
    p = u ∧ q = v ∧ r = w := by
  have e := conjInj (someInj (someInj h).2).2
  have f := conjInj e.2
  exact ⟨e.1,f.1,f.2⟩

theorem templateInj {o r : Op} (h : (num o.template.code : M) = num r.template.code) :
    o = r := by
  have e := B.Fm.code_inj.mp (num_inj.mp h)
  cases o <;> cases r
  · rfl
  · exact (plus_ne_times e).elim
  · exact (plus_ne_power e).elim
  · exact (plus_ne_times e.symm).elim
  · rfl
  · exact (times_ne_power e).elim
  · exact (plus_ne_power e.symm).elim
  · exact (times_ne_power e.symm).elim
  · rfl

theorem operationInj {o r : Op} {j z p q u v : M}
    (h : operation o j z p q = operation r j z u v) :
    o = r ∧ p = u ∧ q = v := by
  obtain ⟨e,f,g⟩ := twoInj h
  have a := locInj g
  have b := locInj a.2
  have c := locInj b.2
  exact ⟨templateInj c.2,e,f⟩

theorem succInj {j z p q : M} (h : succAt j z p = succAt j z q) : p = q :=
  (conjInj (someInj h).2).1

theorem highInj {i j : M} (h : high i = high j) : i = j := add_right_cancel h

theorem high_ne_zero (j : M) : high j ≠ num 0 := by
  rw [high,numeral 2,add_succ]
  exact succ_ne_zero _

theorem high_ne_next (j : M) : high j ≠ high (S j) := by
  intro h
  have e := highInj h
  have t := lt_succ_self j
  rw [← e] at t
  exact lt_irrefl _ t

theorem bin_ne_unary {i j : Nat} (ne : i ≠ j) (a b c : M) :
    bin i a b ≠ unary j c :=
  fun h => tagClash ne h

theorem conj_ne_negAll (p q i r : M) :
    conj p q ≠ unary 2 (bin 4 i r) :=
  fun h => tagClash (i := 3) (j := 4) (by decide) (unaryInj h)

theorem conj_ne_some (p q i r : M) : conj p q ≠ someAt i r :=
  conj_ne_negAll p q i (unary 2 r)

theorem atom_ne_empty (l z : M) : bin 0 (high l) z ≠ emptyAt z :=
  bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _

theorem atom_ne_succ (l j z p : M) : bin 0 (high l) z ≠ succAt j z p :=
  bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _

theorem atom_ne_op (o : Op) (l j z p q : M) :
    bin 0 (high l) z ≠ operation o j z p q :=
  bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _

theorem empty_ne_succ (j z p : M) : emptyAt z ≠ succAt j z p :=
  fun h => high_ne_zero j (someInj h).1.symm

theorem empty_ne_op (o : Op) (j z p q : M) : emptyAt z ≠ operation o j z p q :=
  fun h => high_ne_zero j (someInj h).1.symm

theorem succ_ne_op (o : Op) (j z p q r : M) :
    succAt j z p ≠ operation o j z q r :=
  fun h => conj_ne_some _ _ _ _ (someInj h).2

theorem relationInj {k l : Nat} {d p q r s : M}
    (h : relationAt k d p q = relationAt l d r s) :
    k = l ∧ p = r ∧ q = s := by
  obtain ⟨e,f,g⟩ := twoInj h
  exact ⟨num_inj.mp (pair_inj g).1,e,f⟩

theorem allInj {d p q r s : M} (h : allAt d p q = allAt d r s) :
    p = r ∧ q = s := by
  have e := conjInj (someInj h).2
  exact ⟨e.1,(binInj (binInj e.2).2).2⟩

theorem exInj {d p q r s : M} (h : exAt d p q = exAt d r s) :
    p = r ∧ q = s := by
  have e := conjInj (someInj h).2
  exact ⟨e.1,(conjInj (someInj e.2).2).2⟩

theorem bot_ne_some (i p : M) : botCode M ≠ someAt (high i) p :=
  fun h => high_ne_zero i (binInj (unaryInj h)).1.symm

theorem relation_ne_all {k : Nat} (d p q r s : M) :
    relationAt k d p q ≠ allAt d r s :=
  fun h => high_ne_next d (someInj h).1

theorem relation_ne_ex {k : Nat} (d p q r s : M) :
    relationAt k d p q ≠ exAt d r s :=
  fun h => high_ne_next d (someInj h).1

theorem all_ne_ex (d p q r s : M) : allAt d p q ≠ exAt d r s :=
  fun h => bin_ne_unary (i := 4) (j := 2) (by decide) _ _ _
    (conjInj (someInj h).2).2

#print axioms templateInj
#print axioms operationInj
#print axioms all_ne_ex
end LTF.SUPPLY.Output
