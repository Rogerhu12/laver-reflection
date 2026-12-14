import LTF.TOP3.RunChoice

/-! For inversion it suffices that the free-variable test does not
return one. This is also the exact condition used under a possibly
capturing binder by the safety program. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

open Method

private def freeStep : Raw.A :=
  let x := Raw.A.id.hd
  let n := Raw.A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let atom := either (same x a) (same x b)
  mux n.hd atom atom p (either p q) (both (diff x a) q)

noncomputable def flag (x a : M) := eval Raw.free (pair x a)
def Quiet (x a : M) := flag x a ≠ num 1

theorem quiet (h : Absent x a) : Quiet x a :=
  fun k => oneNe (k.symm.trans (value h))

private theorem flagTree (x a : M) : flag x a = tree freeStep x a := by
  change eval (.foldP Raw.A.id.hd Raw.A.id.tl freeStep) (pair x a) = _
  simp only [atFoldP,atHd,atTl,atId,hdPair,tlPair]

private noncomputable def onPair (x i j : M) : M :=
  if (if x = i then num 1 else num 0 : M) = num 1 then num 1
  else if x = j then num 1 else num 0

private theorem onPairQuiet (h : onPair x i j ≠ num 1) : i ≠ x ∧ j ≠ x := by
  constructor
  · intro e
    apply h
    simp [onPair,e]
  · intro e
    apply h
    simp [onPair,e]

private theorem freeAt (x n p q : M) :
    eval freeStep (pair x (pair n (pair p q))) =
      select (hd n) (onPair x (left n) (right n)) (onPair x (left n) (right n))
        p (if p = num 1 then num 1 else q)
        (if (if x = left n then num 0 else num 1 : M) = num 1 then q else num 0) := by
  simp only [freeStep,treeL,treeR,ok,no,same,diff,both,either,atMux,atIf,
    atHd,atTl,atId,atLit,hdPair,tlPair] <;> rfl

private theorem flagStep (x : M) (h : a ≠ num 0) :
    flag x a =
      select (hd a) (onPair x (left a) (right a)) (onPair x (left a) (right a))
        (flag x (left a)) (if flag x (left a) = num 1 then num 1 else flag x (right a))
        (if (if x = left a then num 0 else num 1 : M) = num 1
          then flag x (right a) else num 0) := by
  rw [flagTree,treeStep _ _ h,freeAt,← flagTree,← flagTree]

theorem Quiet.eq (h : Quiet x (equal i j)) : i ≠ x ∧ j ≠ x := by
  unfold Quiet equal at h
  rw [flagStep _ (packNe 0 [i,j]),tag,tag0,firstArg,secondArg] at h
  exact onPairQuiet h

theorem Quiet.mem (h : Quiet x (H.pack 1 [i,j])) : i ≠ x ∧ j ≠ x := by
  unfold Quiet at h
  rw [flagStep _ (packNe 1 [i,j]),tag,tag1,firstArg,secondArg] at h
  exact onPairQuiet h

theorem Quiet.neg (h : Quiet x (opposite a)) : Quiet x a := by
  unfold Quiet opposite at h
  rw [flagStep _ (packNe 2 [a]),tag,tag2,firstArg] at h
  exact h

theorem Quiet.imp (h : Quiet x (arrow a b)) : Quiet x a ∧ Quiet x b := by
  unfold Quiet arrow at h
  rw [flagStep _ (packNe 3 [a,b]),tag,tag3,firstArg,secondArg] at h
  by_cases e : flag x a = num 1
  · exact (h (if_pos e)).elim
  · rw [if_neg e] at h
    exact ⟨e,h⟩

theorem Quiet.all (h : Quiet x (quant i a)) (n : i ≠ x) : Quiet x a := by
  unfold Quiet quant at h
  rw [flagStep _ (packNe 4 [i,a]),tag,tag4,firstArg,secondArg,if_neg (Ne.symm n),if_pos rfl] at h
  exact h

theorem unusedEq (li : i ≠ x) (lj : j ≠ x) : flag x (equal i j) = num 0 := by
  unfold equal
  rw [flagStep _ (packNe 0 [i,j]),tag,tag0,firstArg,secondArg]
  simp [onPair,Ne.symm li,Ne.symm lj,num_inj]

theorem unusedMem (li : i ≠ x) (lj : j ≠ x) : flag x (H.pack 1 [i,j]) = num 0 := by
  rw [flagStep _ (packNe 1 [i,j]),tag,tag1,firstArg,secondArg]
  simp [onPair,Ne.symm li,Ne.symm lj,num_inj]

theorem unusedNeg (l : flag x a = num 0) : flag x (opposite a) = num 0 := by
  unfold opposite
  rw [flagStep _ (packNe 2 [a]),tag,tag2,firstArg]
  exact l

theorem unusedImp (l : flag x a = num 0) (r : flag x b = num 0) :
    flag x (arrow a b) = num 0 := by
  unfold arrow
  rw [flagStep _ (packNe 3 [a,b]),tag,tag3,firstArg,secondArg,l,r]
  simp [num_inj]

theorem unusedAll (l : flag x a = num 0) : flag x (quant i a) = num 0 := by
  unfold quant
  rw [flagStep _ (packNe 4 [i,a]),tag,tag4,firstArg,secondArg,l]
  simp only [ite_self]

#print axioms Quiet.eq
#print axioms Quiet.imp
#print axioms Quiet.all
end LTF.TOP3.Run
