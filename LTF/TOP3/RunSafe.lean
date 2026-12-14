import LTF.TOP3.RunFree

/-! Inverting the safety fold only below a nonshadowing binder.
A binder named y forces the absence test for x in its body. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

open Method

private def safeStep : Raw.A :=
  let x := Raw.A.id.hd.hd
  let y := Raw.A.id.hd.tl
  let n := Raw.A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let under := Raw.A.ite a x ok (Raw.A.ite a y
    (Raw.A.ite (Raw.A.comp Raw.free (Raw.A.pair x b)) ok no q) q)
  mux n.hd ok ok p (both p q) under

noncomputable def safeFlag (x y a : M) := eval Raw.safe (pair x (pair y a))

theorem safeIff (x y a : M) : Safe x y a ↔ safeFlag x y a = num 1 := result ..

private theorem guardTree (x y a : M) : safeFlag x y a = tree safeStep (pair x y) a :=
  paramFold safeStep ..

private theorem safeAt (x y n p q : M) :
    eval safeStep (pair (pair x y) (pair n (pair p q))) =
      select (hd n) (num 1) (num 1) p (if p = num 1 then q else num 0)
        (if left n = x then num 1 else if left n = y then
          (if flag x (right n) = num 1 then num 0 else q) else q) := by
  simp only [safeStep,treeL,treeR,ok,no,both,atMux,atIf,atComp,atPair,
    atHd,atTl,atId,atLit,hdPair,tlPair] <;> rfl

private theorem guardStep (x y : M) (h : a ≠ num 0) :
    safeFlag x y a =
      select (hd a) (num 1) (num 1) (safeFlag x y (left a))
        (if safeFlag x y (left a) = num 1 then safeFlag x y (right a) else num 0)
        (if left a = x then num 1 else if left a = y then
          (if flag x (right a) = num 1 then num 0 else safeFlag x y (right a))
          else safeFlag x y (right a)) := by
  rw [guardTree,treeStep _ _ h,safeAt,← guardTree,← guardTree]

theorem safeNeg (h : Safe x y (opposite a)) : Safe x y a := by
  unfold opposite at h
  rw [safeIff,guardStep _ _ (packNe 2 [a]),tag,tag2,firstArg] at h
  exact (safeIff ..).mpr h

theorem safeImp (h : Safe x y (arrow a b)) : Safe x y a ∧ Safe x y b := by
  unfold arrow at h
  rw [safeIff,guardStep _ _ (packNe 3 [a,b]),tag,tag3,firstArg,secondArg] at h
  split at h
  · rename_i e
    exact ⟨(safeIff ..).mpr e,(safeIff ..).mpr h⟩
  exact (oneNe h.symm).elim

theorem safeAll (h : Safe x y (quant i a)) (n : i ≠ x) :
    Safe x y a ∧ (i = y → Quiet x a) := by
  unfold quant at h
  rw [safeIff,guardStep _ _ (packNe 4 [i,a]),tag,tag4,firstArg,secondArg,if_neg n] at h
  by_cases e : i = y
  · rw [if_pos e] at h
    split at h
    · exact (oneNe h.symm).elim
    · rename_i p
      exact ⟨(safeIff ..).mpr h,fun _ => p⟩
  rw [if_neg e] at h
  exact ⟨(safeIff ..).mpr h,fun eq => (e eq).elim⟩

#print axioms safeImp
#print axioms safeAll
end LTF.TOP3.Run
