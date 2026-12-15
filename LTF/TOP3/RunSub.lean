import LTF.TOP3.RunSafe

/-! Literal output of each substitution clause. Shadowing returns
the existing body, even if substitution would change it in isolation. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

open Method

private def substStep : Raw.A :=
  let x := Raw.A.id.hd.hd
  let y := Raw.A.id.hd.tl
  let n := Raw.A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let args := [Raw.A.ite a x y a, Raw.A.ite b x y b]
  mux n.hd (Raw.A.tag 0 args) (Raw.A.tag 1 args) (Raw.A.tag 2 [p]) (Raw.A.tag 3 [p,q])
    (Raw.A.tag 4 [a, Raw.A.ite a x b q])

noncomputable def ren (x y i : M) := if i = x then y else i
noncomputable def replaceAt (x y a : M) := eval Raw.subst (pair x (pair y a))

theorem substIff (x y a z : M) : Subst x y a z ↔ replaceAt x y a = z := result ..

private theorem renTree (x y a : M) : replaceAt x y a = tree substStep (pair x y) a :=
  paramFold substStep ..

private theorem renameAt (x y n p q : M) :
    eval substStep (pair (pair x y) (pair n (pair p q))) =
      select (hd n) (equal (ren x y (left n)) (ren x y (right n)))
        (H.pack 1 [ren x y (left n),ren x y (right n)])
        (opposite p) (arrow p q) (quant (left n) (if left n = x then right n else q)) := by
  simp only [substStep,treeL,treeR,atMux,atIf,atPair,atHd,atTl,atId,atLit,
    hdPair,tlPair,Raw.A.tag,Raw.A.list] <;> rfl

private theorem renStep (x y : M) (h : a ≠ num 0) :
    replaceAt x y a =
      select (hd a) (equal (ren x y (left a)) (ren x y (right a)))
        (H.pack 1 [ren x y (left a),ren x y (right a)])
        (opposite (replaceAt x y (left a))) (arrow (replaceAt x y (left a)) (replaceAt x y (right a)))
        (quant (left a) (if left a = x then right a else replaceAt x y (right a))) := by
  rw [renTree,treeStep _ _ h,renameAt,← renTree,← renTree]

theorem renEq (x y i j : M) :
    replaceAt x y (equal i j) = equal (ren x y i) (ren x y j) := by
  unfold equal
  rw [renStep _ _ (packNe 0 [i,j]),tag,tag0,firstArg,secondArg]

theorem renMem (x y i j : M) :
    replaceAt x y (H.pack 1 [i,j]) = H.pack 1 [ren x y i,ren x y j] := by
  rw [renStep _ _ (packNe 1 [i,j]),tag,tag1,firstArg,secondArg]

theorem renNeg (x y a : M) :
    replaceAt x y (opposite a) = opposite (replaceAt x y a) := by
  unfold opposite
  rw [renStep _ _ (packNe 2 [a]),tag,tag2,firstArg]

theorem renImp (x y a b : M) :
    replaceAt x y (arrow a b) = arrow (replaceAt x y a) (replaceAt x y b) := by
  unfold arrow
  rw [renStep _ _ (packNe 3 [a,b]),tag,tag3,firstArg,secondArg]

theorem renAll (x y i a : M) :
    replaceAt x y (quant i a) = quant i (if i = x then a else replaceAt x y a) := by
  unfold quant
  rw [renStep _ _ (packNe 4 [i,a]),tag,tag4,firstArg,secondArg]

#print axioms renEq
#print axioms renNeg
#print axioms renImp
#print axioms renAll
end LTF.TOP3.Run
