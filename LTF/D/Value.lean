import LTF.D.Boundary

namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add mul)
variable {n : Nat} {Γ : Context n}

theorem notLtZero (x : Term n) : Proof Γ (.neg (.lt x (num 0))) := by
  have h : Proof [] (.all (.neg (.eq (num 0) (add x.lift (Laver.Arith.next (var 0)))))) := by
    apply Proof.gen
    apply Proof.negI (q := .eq (Laver.Arith.next (add x.lift (var 0))) (num 0))
    · exact sym (tr (.here _ _) (.base (.addS x.lift (var 0))))
    · exact .base (.nz _)
  exact .negI h.closed (.mp (.fst (.base (.ldef x (num 0)))) (.here _ _))

theorem addNotLt (x y : Term n) : Proof Γ (.neg (.lt (add x y) y)) := by
  let p : Form (n+1) := .neg (.lt (add x.lift (var 0)) (var 0))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact notLtZero _
    · simp only [p, Form.sub, Term.sub, skeep]
      apply Proof.negI (q := .lt (add x.lift (var 0)) (var 0))
      · apply Proof.mp (cancelSuccLt (add x.lift (var 0)) (var 0)).closed
        exact leftLt (sym (.base (.addS x.lift (var 0)))) (.here _ _)
      · exact (Proof.here p []).more _
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

theorem positiveMultiple (d z u : Term n) (hz : Proof Γ (.lt z d)) :
    Proof Γ (.neg (.eq z (mul d (Laver.Arith.next u)))) := by
  let a := Form.eq z (mul d (Laver.Arith.next u))
  have e := tr (Proof.here a Γ) (.base (.mulS d u))
  exact .negI (leftLt (sym e) (hz.more a)) (addNotLt _ _)

theorem excludeDivisor (d z : Term n) :
    Proof [] (.imp (.lt z d) (.imp (.neg (.eq z (num 0))) (.neg (dividesF d z)))) := by
  let p : Form (n+1) := .neg (.eq z.lift (mul d.lift (var 0)))
  let lt := Form.lt z d
  let ne := Form.neg (.eq z (num 0))
  let Δ := [ne,lt]
  have h : Proof Δ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      apply Proof.negI (q := .eq z (num 0))
      · exact tr (.here _ _) (.base (.mul0 d))
      · exact (Proof.here ne [lt]).more _
    · have b : Proof (raiseCtx Δ) lt.lift := .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [lt, Form.lift, Form.sub, shiftEq] at b
      simp only [p, Form.sub, Term.sub, skeep]
      exact (positiveMultiple d.lift z.lift (var 0) b).more _
  exact .intro (.intro (.negI (h.more (dividesF d z)) (.here _ _)))

theorem mulOneLeft (x : Term n) : Proof Γ (.eq (mul (num 1) x) x) := by
  let p : Form (n+1) := .eq (mul (num 1) (var 0)) (var 0)
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · exact .base (.mul0 (num 1))
    · exact tr (.base (.mulS (num 1) (var 0))) (addR (num 1) (.here _ _))
  exact (h.spec x).closed

theorem unitDivisor (z : Term n) : Proof Γ (dividesF (two (num 0)) z) := by
  apply Proof.exI z
  change Proof Γ (.eq (z.lift.sub (Sub.plug z)) (mul (two (num 0)) z))
  rw [unplug]
  have h := Proof.replace (Γ := Γ) (.eq (mul (var 0) z.lift) z.lift)
    (sym (.base (.pow0 (num 2))) : Proof Γ (.eq (num 1) (two (num 0))))
  simp only [Form.inst, Form.sub, Term.sub, unplug] at h
  exact sym (h (mulOneLeft _))

theorem valueExists (s z : Term n) :
    Proof [] (.imp (.lt z (two s)) (.imp (.neg (.eq z (num 0)))
      (.ex (valueF s.lift (var 0) z.lift)))) := by
  apply Proof.intro
  apply Proof.intro
  apply valueFromEnds (unitDivisor _)
  exact .mp (.mp (excludeDivisor (two s) z).closed ((Proof.here _ []).more _)) (.here _ _)

def valueSentence : Form 0 :=
  .all (.all (.imp (.lt (var 0) (two (var 1))) (.imp (.neg (.eq (var 0) (num 0)))
    (.ex (valueF (var 2) (var 0) (var 1))))))

theorem valueProof : PA valueSentence := .gen (.gen (valueExists (var 1) (var 0)))

end LTF.D.Internal
