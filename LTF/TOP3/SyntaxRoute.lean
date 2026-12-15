import LTF.TOP3.SyntaxPolarity
import LTF.TOP3.Sign

/-! A fixed descent in the right-hand portion of the original embedding
matrix. Only constructor equations for open formula arguments are used
when passing to numerical codes. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open LTF.B (Fm)
open LTF.LA2.Checker (opposite arrow quant)
variable {M : Type} [Ops M] [IsPA M] {u : M}

inductive RightPath : Nat → Fm → Prop where
  | base (a : Fm) : RightPath 0 a
  | flip {n a} : RightPath n a → RightPath (n+1) (.neg a)
  | right {n a b} : RightPath n b → RightPath (n+1) (.imp a b)
  | bind {n i a} : RightPath n a → RightPath (n+1) (.all i a)

theorem route : RightPath 17 B.embedding.body := by
  apply RightPath.flip
  apply RightPath.right
  apply RightPath.flip
  apply RightPath.flip
  apply RightPath.bind
  apply RightPath.flip
  apply RightPath.flip
  apply RightPath.bind
  apply RightPath.flip
  apply RightPath.flip
  apply RightPath.right
  apply RightPath.flip
  apply RightPath.flip
  apply RightPath.right
  apply RightPath.flip
  apply RightPath.flip
  apply RightPath.right
  exact .base _

private theorem routeNeg (a : Fm) :
    (num (Fm.neg a).code : M) = opposite (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem routeImp (a b : Fm) :
    (num (Fm.imp a b).code : M) = arrow (num a.code) (num b.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem routeAll (i : Nat) (a : Fm) :
    (num (Fm.all i a).code : M) = quant (num i) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem nonzero {x : M} (h : lt x (tower u)) : ∃ y, u = S y := by
  rcases zero_or_succ u with e|e
  · rw [e,start] at h
    exact (not_lt_zero _ h).elim
  exact e

theorem RightPath.heightBound {n : Nat} {a : Fm} (r : RightPath n a)
    (h : lt (num a.code) (tower u)) : lt (num n) u := by
  induction r generalizing u with
  | base a =>
    obtain ⟨i,rfl⟩ := nonzero h
    exact zero_lt_succ _
  | flip f ih =>
    obtain ⟨i,rfl⟩ := nonzero h
    rw [routeNeg] at h
    rw [numeral]
    exact succ_lt_succ (ih (smallerNeg h))
  | right f ih =>
    obtain ⟨i,rfl⟩ := nonzero h
    rw [routeImp] at h
    rw [numeral]
    exact succ_lt_succ (ih (smallerArrow h).2)
  | bind f ih =>
    obtain ⟨i,rfl⟩ := nonzero h
    rw [routeAll] at h
    rw [numeral]
    exact succ_lt_succ (ih (smallerAll h))

#print axioms route
#print axioms RightPath.heightBound
end LTF.TOP3.Command.Syntax
