import LTF.D.Bind

/-! The first-row test uniformly at the input 2^t, inside PA. -/
namespace LTF.D.Internal

set_option maxHeartbeats 1500000

open Laver.Arith
open Laver.Arith.Term (var num add mul pow)

variable {n : Nat} {Γ : Context n} {a b c : Term n}

theorem mulL (x : Term n) (h : Proof Γ (.eq a b)) : Proof Γ (.eq (mul x a) (mul x b)) := by
  have k := Proof.replace (.eq (mul x.lift a.lift) (mul x.lift (var 0))) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl _)

theorem rightLt (h : Proof Γ (.lt a b)) (k : Proof Γ (.eq b c)) : Proof Γ (.lt a c) := by
  have u := Proof.replace (.lt a.lift (var 0)) k
  simp only [Form.inst, Form.sub, Term.sub, unplug] at u
  exact u h

theorem selfNext (x : Term n) : Proof Γ (.lt x (Laver.Arith.next x)) := by
  apply Proof.mp (Proof.snd (Proof.base (.ldef x (Laver.Arith.next x))))
  apply Proof.exI (num 0)
  change Proof Γ (.eq ((Laver.Arith.next x).lift.sub (Sub.plug (num 0)))
    (add (x.lift.sub (Sub.plug (num 0))) (Laver.Arith.next (num 0))))
  rw [unplug, unplug]
  exact addL x (.base (.numeral 0))

theorem zeroPlus (x : Term n) : Proof Γ (.eq (add (num 0) x) x) := by
  let p : Form (n+1) := .eq (add (num 0) (var 0)) (var 0)
  have z : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · exact .base (.add0 (num 0))
    · exact tr (.base (.addS (num 0) (var 0))) (addR (num 1) (.here _ _))
  exact (z.spec x).closed

theorem twice (x : Term n) : Proof Γ (.eq (mul x (num 2)) (add x x)) := by
  have h : Proof Γ (.eq (mul x (num 1)) x) :=
    tr (mulL x (.base (.numeral 0))) (tr (.base (.mulS x (num 0)))
      (tr (addR x (.base (.mul0 x))) (zeroPlus x)))
  exact tr (mulL x (.base (.numeral 1))) (tr (.base (.mulS x (num 1))) (addR x h))

theorem doubleLt (x : Term n) : Proof [] (.imp (.lt (num 0) x) (.lt x (add x x))) := by
  apply Proof.intro
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef (num 0) x))) (.here _ _)) ?_
  have h := Proof.here (.eq x.lift (add (num 0) (Laver.Arith.next (var 0))))
    (raiseCtx [.lt (num 0) x])
  simp only [Form.lift, Form.sub, shiftEq, Term.lift]
  apply Proof.mp (Proof.snd (Proof.base (.ldef x.lift (add x.lift x.lift))))
  apply Proof.exI (var 0)
  change Proof _ (.eq ((add x.lift x.lift).lift.sub (Sub.plug (var 0)))
    (add (x.lift.lift.sub (Sub.plug (var 0))) (Laver.Arith.next (var 0))))
  rw [unplug, unplug]
  exact addL x.lift (tr h (zeroPlus _))

def two (x : Term n) : Term n := pow (num 2) x

theorem powGrowth (x : Term n) (h : Proof Γ (.lt (num 0) (two x))) :
    Proof Γ (.lt (two x) (two (Laver.Arith.next x))) := by
  have e : Proof Γ (.eq (two (Laver.Arith.next x)) (add (two x) (two x))) :=
    tr (.base (.powS (num 2) x)) (twice _)
  exact rightLt ((doubleLt (two x)).closed.mp h) (sym e)

theorem powPos (x : Term n) : Proof Γ (.lt (num 0) (two x)) := by
  let p : Form (n+1) := .lt (num 0) (two (var 0))
  have z : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · have o : Proof (n:=n) [] (.lt (num 0) (num 1)) :=
        rightLt (selfNext (num 0)) (sym (.base (.numeral 0)))
      exact rightLt o (sym (.base (.pow0 (num 2))))
    · have h := Proof.here p []
      exact ltTrans h (powGrowth (var 0) h)
  exact (z.spec x).closed

def atNext (t s z : Term n) : Form n :=
  (certF (Laver.Arith.next t) s z).toForm

def avoid (t s z : Term n) : Form n :=
  .neg (cellF (two s) z (num 1) (two t) (num 0)).toForm

set_option maxRecDepth 4096 in
theorem powerTest :
    Proof [] (.imp (atNext (var 2) (var 1) (var 0) : Form 3)
      (.and (atNext (var 2) (var 1) (var 0)) (avoid (var 2) (var 1) (var 0)))) := by
  let h := Proof.here (atNext (var 2) (var 1) (var 0) : Form 3) []
  let r : Form 4 := .imp (.lt (num 0) (var 0))
    (.neg (cellF (two (var 2)) (var 1) (num 1) (var 0) (num 0)).toForm)
  have k : Proof (n:=3) [atNext (var 2) (var 1) (var 0)] (below (two (Laver.Arith.next (var 2))) r) :=
    h.snd.snd.snd.snd
  have u := specializeBelow k (powGrowth (var 2) (powPos _))
  exact .intro (.pair h (.mp u (powPos (var 2))))

def powerSentence : Form 0 := .imp ltSentence (.all (.ex (.ex
  (.and (atNext (var 2) (var 1) (var 0)) (avoid (var 2) (var 1) (var 0))))))

set_option maxRecDepth 4096 in
theorem ltPower : PA powerSentence := by
  apply Proof.intro
  apply Proof.gen
  have h : Proof [ltSentence.lift] (.all (.ex (.ex
      (certF (var 2) (var 1) (var 0)).toForm))) := .here _ _
  exact .mp (mapEx (mapEx powerTest)).closed (h.spec (Laver.Arith.next (var 0)))

end LTF.D.Internal
