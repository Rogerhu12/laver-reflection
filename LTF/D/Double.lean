import LTF.D.BlockOrder
import LTF.D.Shift

/-! Doubling a zero while staying inside the current table carries
the same divisibility witness to the next power of two. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul)
variable {n : Nat} {Γ : Context n}

theorem doubleMono {p q : Term n} (h : Proof Γ (.lt p q)) :
    Proof Γ (.lt (add p p) (add q q)) :=
  ltTrans (Block.ltAddL p h) (Block.ltAddR q h)

private theorem twoTimes (u : Term n) : Proof Γ (.eq (mul (num 2) u) (add u u)) := by
  let p : Form (n+1) := .eq (mul (num 2) (var 0)) (add (var 0) (var 0))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · exact tr (.base (.mul0 (num 2))) (sym (.base (.add0 (num 0))))
    · let x : Term (n+1) := var 0
      have l := addR (num 2) (Proof.here p [])
      have k : Proof [p] (.eq (add (add x x) (num 2))
          (Laver.Arith.next (Laver.Arith.next (add x x)))) :=
        tr (addL (add x x) (.base (.numeral 1))) (.base (.addS (add x x) (num 1)))
      have r : Proof [p] (.eq (add (Laver.Arith.next x) (Laver.Arith.next x))
          (Laver.Arith.next (Laver.Arith.next (add x x)))) :=
        tr (succAdd x (Laver.Arith.next x)) (addR (num 1) (.base (.addS x x)))
      exact tr (.base (.mulS (num 2) x)) (tr l (tr k (sym r)))
  exact (h.spec u).closed

private theorem doubleDivides {t p : Term n} (v : Proof Γ (dividesF (two t) p)) :
    Proof Γ (dividesF (two (Laver.Arith.next t)) (add p p)) := by
  apply Proof.exE v
  rw [divLift]
  let u : Term (n+1) := var 0
  let D := two t.lift
  have h := Proof.here (.eq p.lift (mul D u)) (raiseCtx Γ)
  have e := tr (addL p.lift h) (addR (mul D u) h)
  exact divIntro u (tr e (tr (sym (mulAdd D u u))
    (tr (mulL D (sym (twoTimes u))) (tr (sym (mulAssoc D (num 2) u))
      (mulR u (sym (.base (.powS (num 2) t.lift))))))))

theorem doubleZero {d M a p t : Term n} (f : Proof Γ (active d M a))
    (hp : Proof Γ (.lt (num 0) p)) (small : Proof Γ (.lt (add p p) d))
    (z : Proof Γ (C d M a p (num 0))) (v : Proof Γ (dividesF (two t) p)) :
    Proof Γ (.and (.lt (num 0) (add p p))
      (.and (C d M a (add p p) (num 0)) (dividesF (two (Laver.Arith.next t)) (add p p)))) :=
  .pair (ltTrans hp ((doubleLt p).closed.mp hp))
    (.pair (shiftValue f z small z) (doubleDivides v))

end LTF.D.Internal.Step
