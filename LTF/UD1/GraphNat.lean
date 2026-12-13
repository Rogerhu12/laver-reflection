import LTF.U1.Readout

/-! The B natural-number predicate is produced by capture-avoiding
substitution. At a slot above 7 none of its binders must be moved.
Reason about the substitution once, before reading the formula. -/
namespace LTF.UD1.GraphNat
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1.Arithmetic
open Statement (inductiveAtZero)

section
open LTF.B
open LTF.B.Fm

private def envAt (x : Nat) := Fm.setAt id 0 x

private theorem sameBinder (x z : Nat) (hx : x ≠ z) (a : Fm) :
    Fm.binder (envAt x) z a = z := by
  have n : Fm.clash (envAt x) z a ≠ true := by
    intro h
    obtain ⟨i,_,hi,e⟩ := (Fm.clash_iff ..).mp h
    by_cases k : i = 0
    · exact hx (by simpa [envAt,Fm.setAt,k] using e)
    · exact hi (by simpa [envAt,Fm.setAt,k] using e)
  simp [Fm.binder,n]

private theorem under (x z : Nat) (hx : x ≠ z) (hz : z ≠ 0) (p : Fm) :
    (Fm.all z p).rename (envAt x) = Fm.all z (p.rename (envAt x)) := by
  have e : Fm.setAt (envAt x) z z = envAt x := by
    funext i
    by_cases h : i = z
    · simp [h,Fm.setAt,envAt,hz]
    · simp [Fm.setAt,h]
  simp only [Fm.rename,sameBinder x z hx,e]

private theorem moveImp (x : Nat) (a b : Fm) :
    (Fm.imp a b).rename (envAt x) =
      Fm.imp (a.rename (envAt x)) (b.rename (envAt x)) := rfl
private theorem moveNeg (x : Nat) (a : Fm) :
    (Fm.neg a).rename (envAt x) = Fm.neg (a.rename (envAt x)) := rfl

private theorem substituted (x : Nat) (h : 8 ≤ x) :
    (X.natFm 0).subCA 0 x = X.natFm x := by
  change (X.natFm 0).rename (envAt x) = _
  simp [X.natFm,X.natAt,X.base,X.step,X.member,X.eval,emptyAt,B.succAt,
    ZFHelpers.iffF,ZFHelpers.andF,ZFHelpers.orF,moveImp,moveNeg,
    under x 3 (by omega) (by decide),under x 4 (by omega) (by decide),
    under x 5 (by omega) (by decide),under x 7 (by omega) (by decide)] <;> simp [Fm.rename,envAt,Fm.setAt]

end

theorem literal {m : Nat} (x : Fin m) (h : 8 ≤ x.val) :
    OpenB.read (B.ArithGraph.natural x) = inductiveAtZero.change 0 x.val := by
  simp only [OpenB.read,B.ArithGraph.natural,substituted x.val h]
  rfl

theorem at160 (x : Fin 160) (h : 8 ≤ x.val) :
    nat x = inductiveAtZero.change 0 x.val := literal x h

#print axioms literal

end LTF.UD1.GraphNat
