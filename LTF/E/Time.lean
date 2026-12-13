import LTF.E.RestrictionQuery
import LTF.A.Numerals

/-! PA timing for the very same record. The extra three columns before
the lower bound belong to the anchor construction. -/
namespace LTF.E.Coded
open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal (ltTrans)
open LTF.I
open LTF.A.Outer (ltCong addCong mulCong addNum mulNum symm ltNum ltSelf)

variable {n : Nat} {Γ : Context n}

private theorem dist : Proof Γ (.eq (Query.distance (num 8)) (num 144)) :=
  A.Outer.trans (mulCong (.refl _) (A.Outer.trans (addCong (mulNum 2 8) (.refl _)) (addNum 16 2)))
    (mulNum 8 18)

private theorem start : Proof Γ (.eq (Query.qualifiedIndex (num 2) (num 8)) (num 162)) := by
  have h : Proof Γ (.eq (add (add (num 2) (num 1)) (Query.distance (num 8))) (num 147)) :=
    A.Outer.trans (addCong (addNum 2 1) dist) (addNum 3 144)
  have l : Proof Γ (.eq (Query.lastIndex (num 2) (num 8)) (num 160)) :=
    A.Outer.trans (addCong (A.Outer.trans (addCong h (.refl _)) (addNum 147 3)) (addNum 8 2)) (addNum 150 10)
  exact A.Outer.trans (addCong l (.refl _)) (addNum 160 2)

private theorem gain (x y : Term n) (j : Nat) (e : Proof Γ (.eq y (num (j+1)))) :
    Proof Γ (.lt x (add x y)) :=
  A.Outer.Order.ltI (num j) (addCong (.refl _) (A.Outer.trans e (.base (.numeral j))))

private theorem before (k : Term n) :
    Proof Γ (.lt k (Query.answerIndex k (num 8))) :=
  ltTrans (ltSelf k) (ltTrans (gain _ _ 143 dist) (gain _ _ 1 (.refl _)))

private theorem later (k : Term n) :
    Proof Γ (.lt (Query.answerIndex k (num 8)) (Query.lastIndex k (num 8))) := by
  let u := add (add k (num 1)) (Query.distance (num 8))
  have e : Proof Γ (.eq (add u (num 3)) (Laver.Arith.next (add u (num 2)))) :=
    A.Outer.trans (addCong (.refl _) (.base (.numeral 2))) (.base (.addS _ _))
  exact ltTrans (ltCong (.refl _) (symm e) (ltSelf _)) (gain _ _ 9 (addNum 8 2))

set_option maxRecDepth 4096 in
theorem time (Δ : Context 8) : restriction.Time Δ := by
  let Γ := restriction.queryCtx Δ
  let k : Term 12 := var 2
  let len := length.lift.lift.lift.lift
  have scope : Proof Γ (Query.insertRecord queryScope) := .here _ _
  have w : Proof Γ (Query.insertRecord window) := scope.fst
  have lo : Proof Γ (.neg (.lt k (num 165))) := w.fst
  have hi : Proof Γ (.neg (.lt len (Query.lastIndex k (num 8)))) := w.snd
  have kept : Proof Γ record.lift.lift.lift := (Proof.here _ _).more _
  have lower : Proof Γ (.neg (.lt k (Query.qualifiedIndex (num 2) (num 8)))) := by
    apply Proof.negI (q := .lt k (num 165))
    · exact ltTrans (ltCong (.refl _) start (.here _ _))
        (ltNum (show 162 < 165 by decide))
    · exact lo.more _
  have al : Proof Γ (.neg (.lt restriction.answer (num 165))) :=
    .negI (ltTrans (before k) (.here _ _)) (lo.more _)
  have ah : Proof Γ (.neg (.lt len restriction.answer)) :=
    .negI (ltTrans (.here _ _) (later k)) (hi.more _)
  exact .pair (.pair lower hi) (.pair kept (.pair al ah))

end LTF.E.Coded
