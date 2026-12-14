import LTF.TOP3.RunChoice
import LTF.TOP3.SyntaxBand

/-! Position data for an internally large syntax tree. The first
instruction is the head of p. An instruction 0 chooses the left
projection, and 1 the right projection. No variable is enumerated by
its numerical value. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.B
open LTF.TOP3.Run (eval evalDef iter atPair atIf atId atLit atTl atHd atComp atPrim
  iterNext iterZero tlPair hdPair hd tl left right)
variable {M : Type} [Ops M] [IsPA M] {N : Nat}
variable {x y z w : (Fin N → M) → M}

private def fork : Raw.A :=
  .pair (.ite Raw.A.id.tl.hd (.lit 0) Raw.A.id.hd.tl.hd Raw.A.id.hd.tl.tl.hd)
    Raw.A.id.tl.tl

private def branch : Raw.A := .comp fork Raw.A.id.tl.tl

private def path : Raw.A := .prim Raw.A.id.hd Raw.A.id.tl branch

private noncomputable def readPair (x n : M) := eval path (pair x n)

private theorem asIter (x n : M) : readPair x n = iter branch (pair x n) x n := by
  unfold readPair path
  rw [atPrim,atHd,atTl,atId,hdPair,tlPair]

private theorem initial (x : M) : readPair x (num 0) = x := by
  rw [asIter,iterZero]

private theorem unchanged (a b x n : M) : iter branch a x n = iter branch b x n := by
  have f := Run.iterDef branch a x
  have g := Run.iterDef branch b x
  let P := fun i => ∃ t, iter branch a x i = t ∧ iter branch b x i = t
  have p : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and
      (app₂ (R := fun i t => iter branch a x i = t) f (dt_var 1) (dt_var 0))
      (app₂ (R := fun i t => iter branch b x i = t) g (dt_var 1) (dt_var 0))
  suffices P n by
    obtain ⟨_,h,k⟩ := this
    exact h.trans k.symm
  apply induction_on _ p
  · exact ⟨x,iterZero ..,iterZero ..⟩
  rintro i ⟨y,h,k⟩
  refine ⟨eval fork y,?_,?_⟩ <;>
    first | (rw [iterNext,h,branch,atComp,atTl,atTl,atId,tlPair,tlPair]) |
      (rw [iterNext,k,branch,atComp,atTl,atTl,atId,tlPair,tlPair])

private theorem readNext (x n : M) :
    readPair x (S n) = eval fork (readPair x n) := by
  rw [asIter,iterNext]
  have h := unchanged (pair x (S n)) (pair x n) x n
  rw [h,← asIter,branch,atComp,atTl,atTl,atId,tlPair,tlPair]

private theorem readDef (u : DT x) (v : DT y) (r : DT z) :
    DP (fun e => readPair (x e) (y e) = z e) :=
  app₂ (R := fun a b : M => eval path a = b) (evalDef path) (dt_pair u v) r

private theorem consume (x n : M) :
    readPair x (S n) = readPair (eval fork x) n := by
  let P := fun i => ∃ y, readPair x (S i) = y ∧ readPair (eval fork x) i = y
  have p : Definable P := by
    unfold Definable P S
    apply dp_ex
    apply dp_and <;> apply readDef <;> definable
  suffices P n by
    obtain ⟨_,h,k⟩ := this
    exact h.trans k.symm
  apply induction_on _ p
  · exact ⟨eval fork x,by rw [readNext,initial],initial _⟩
  rintro i ⟨y,h,k⟩
  exact ⟨eval fork y,by rw [readNext,h],by rw [readNext,k]⟩

noncomputable def visit (c n p : M) := hd (readPair (pair c p) n)

theorem visitDef (a : DT x) (b : DT y) (c : DT z) (d : DT w) :
    DP (fun e => visit (x e) (y e) (z e) = w e) := by
  have f : Definable₂ (fun i j : M => eval path.hd i = j) := evalDef _
  have h : (fun e => visit (x e) (y e) (z e) = w e) =
      (fun e => eval path.hd (pair (pair (x e) (z e)) (y e)) = w e) := by
    funext e
    rw [atHd] <;> rfl
  rw [h]
  exact app₂ (R := fun i j : M => eval path.hd i = j) f (dt_pair (dt_pair a c) b) d

theorem root (c p : M) : visit c (num 0) p = c := by
  rw [visit,initial,hdPair]

theorem visitLeft (c n p : M) :
    visit c (S n) (pair (num 0) p) = visit (left c) n p := by
  have h : eval fork (pair c (pair (num 0) p)) = pair (left c) p := by
    simp only [fork,atPair,atIf,atHd,atTl,atId,atLit,hdPair,tlPair,if_pos rfl,left] <;> simp
  rw [visit,consume,h] <;> rfl

theorem visitRight (c n p : M) :
    visit c (S n) (pair (num 1) p) = visit (right c) n p := by
  have h : eval fork (pair c (pair (num 1) p)) = pair (right c) p := by
    simp only [fork,atPair,atIf,atHd,atTl,atId,atLit,hdPair,tlPair,num_inj,right] <;> simp
  rw [visit,consume,h] <;> rfl

#print axioms visitDef
#print axioms visitLeft
#print axioms visitRight
end LTF.TOP3.Command.Syntax
