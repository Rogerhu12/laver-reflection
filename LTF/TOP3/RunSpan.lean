import LTF.TOP3.RunUnchanged

/-! Read the checks that choose the two new variables of a raw
separation or replacement instance. The formula may be nonstandard. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker Method
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

private def bigger (a b : Raw.A) := a.add (b.sub a)

private def spanStep : Raw.A :=
  let n := Raw.A.id.hd
  let a := treeL n
  let b := treeR n
  let p := Raw.A.id.tl.hd
  let q := Raw.A.id.tl.tl
  let atom := Raw.A.add (bigger a b) ok
  mux n.hd atom atom p (bigger p q) (bigger (a.add ok) q)

noncomputable def upper (x y : M) := add x (sub y x)
noncomputable def width (a : M) := eval Raw.span a

theorem lowerLeft (x y : M) : le x (upper x y) := le_add_right ..

theorem lowerRight (x y : M) : le y (upper x y) := by
  rcases lt_trichotomy x y with h|e|h
  · obtain ⟨n,rfl⟩ := lt_iff_add.mp h
    rw [upper,subAdd]
    exact le_refl _
  · subst y
    exact lowerLeft ..
  exact le_trans (le_of_lt h) (lowerLeft ..)

private theorem widthTree (a : M) :
    width a = tree (spanStep.comp Raw.A.id.tl) (num 0) a := by
  change eval (Raw.A.fold Raw.A.id spanStep) a = _
  unfold Raw.A.fold
  rw [atFoldP,atLit,atId]

private theorem atWidth (n l r : M) :
    eval (spanStep.comp Raw.A.id.tl) (pair (num 0) (pair n (pair l r))) =
      select (hd n) (S (upper (left n) (right n))) (S (upper (left n) (right n)))
        l (upper l r) (upper (S (left n)) r) := by
  simp only [spanStep,bigger,treeL,treeR,ok,atComp,atMux,atHd,atTl,atId,
    atAdd,atSub,atLit,hdPair,tlPair] <;> rfl

private theorem widthStep (h : a ≠ num 0) :
    width a = select (hd a) (S (upper (left a) (right a))) (S (upper (left a) (right a)))
      (width (left a)) (upper (width (left a)) (width (right a)))
      (upper (S (left a)) (width (right a))) := by
  rw [widthTree,treeStep _ _ h,atWidth,← widthTree,← widthTree]

theorem widthEq (i j : M) : width (equal i j) = S (upper i j) := by
  unfold equal
  rw [widthStep (packNe 0 [i,j]),tag,tag0,firstArg,secondArg]

theorem widthMem (i j : M) : width (H.pack 1 [i,j]) = S (upper i j) := by
  rw [widthStep (packNe 1 [i,j]),tag,tag1,firstArg,secondArg]

theorem widthNeg (a : M) : width (opposite a) = width a := by
  unfold opposite
  rw [widthStep (packNe 2 [a]),tag,tag2,firstArg]

theorem widthImp (a b : M) : width (arrow a b) = upper (width a) (width b) := by
  unfold arrow
  rw [widthStep (packNe 3 [a,b]),tag,tag3,firstArg,secondArg]

theorem widthAll (i a : M) : width (quant i a) = upper (S i) (width a) := by
  unfold quant
  rw [widthStep (packNe 4 [i,a]),tag,tag4,firstArg,secondArg]

#print axioms widthAll
end LTF.TOP3.Run
