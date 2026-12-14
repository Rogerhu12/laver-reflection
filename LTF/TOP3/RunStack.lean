import LTF.TOP3.RunTail

/-! An internally indexed stack for each fixed program and parameter.
Each cell retains the full preceding stack, so an internal distance
can be read without converting that distance to an external number. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B
variable {M : Type} [Ops M] {n : Nat}
  {a b c f : Raw.A} {x d i j k p q y z : M}

variable [IsPA M]

noncomputable def left (x : M) := hd (tl x)
noncomputable def right (x : M) := hd (tl (tl x))

private theorem hdLe (x : M) : le (hd x) x := by
  rcases H.zero_or_pair x with rfl|⟨u,v,rfl⟩
  · exact .inr hdZero
  · rw [hdPair]
    exact le_of_lt (fst_lt_pair _ _)

private theorem tlLe (x : M) : le (tl x) x := by
  rcases H.zero_or_pair x with rfl|⟨u,v,rfl⟩
  · exact .inr tlZero
  · rw [tlPair]
    exact le_of_lt (snd_lt_pair _ _)

private theorem tlSmall (x : M) : le (tl (S x)) x := by
  obtain ⟨u,v,e⟩ := (H.zero_or_pair (S x)).resolve_left
    (by intro z; have p := zero_lt_succ x; rw [z] at p; exact lt_irrefl _ p)
  apply lt_succ.mp
  rw [e,tlPair]
  exact snd_lt_pair _ _

theorem leftLe (x : M) : le (left (S x)) x := le_trans (hdLe _) (tlSmall x)

theorem rightLe (x : M) : le (right (S x)) x :=
  le_trans (hdLe _) (le_trans (tlLe _) (tlSmall x))

private noncomputable def push (f : Raw.A) (p i r : M) :=
  pair (eval f (pair p (pair (S i) (pair
    (hd (tails r (sub i (left (S i)))))
    (hd (tails r (sub i (right (S i))))))))) r

private theorem atStep (a f : Raw.A) (x i r : M) :
    eval (.makeStep a f) (pair x (pair i r)) = push f (eval a x) i r := by
  simp only [Raw.A.makeStep,Raw.A.child,atComp,atPair,atPos,atSub,atHd,atTl,
    atId,atAdd,atLit,hdPair,tlPair] <;> rfl

noncomputable def stack (f : Raw.A) (p k : M) :=
  iter (.makeStep .id f) p (num (B.cons 0 0)) k

theorem stackDef (f : Raw.A) (p : M) : Definable₂ (fun k y => stack f p k = y) :=
  iterDef _ _ _

private theorem stackNext (f : Raw.A) (p k : M) :
    stack f p (S k) = push f p k (stack f p k) := by
  unfold stack
  rw [iterNext,atStep,atId]

private theorem stackAgrees (a f : Raw.A) (x k : M) :
    iter (.makeStep a f) x (num (B.cons 0 0)) k = stack f (eval a x) k := by
  let u := iter (.makeStep a f) x (num (B.cons 0 0))
  let v := stack f (eval a x)
  let Q := fun i => ∃ z, u i = z ∧ v i = z
  have d : Definable Q := by
    unfold Definable Q u v
    apply dp_ex
    apply dp_and
    · apply app₂ (iterDef (.makeStep a f) x (num (B.cons 0 0))) <;> definable
    · apply app₂ (stackDef f (eval a x)) <;> definable
  suffices Q k by
    obtain ⟨_,h,g⟩ := this
    exact h.trans g.symm
  apply induction_on k d
  · exact ⟨_,iterZero ..,iterZero ..⟩
  · rintro i ⟨z,h,g⟩
    unfold u at h
    unfold v at g
    refine ⟨push f (eval a x) i z,?_,?_⟩
    · unfold u
      rw [iterNext,atStep,h]
    · unfold v
      rw [stackNext,g]

theorem access (f : Raw.A) (p i j : M) :
    tails (stack f p (add i j)) j = stack f p i := by
  let Q := fun k => ∃ z, stack f p (add i k) = z ∧ tails z k = stack f p i
  have d : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_and
    · apply app₂ (stackDef f p) <;> definable
    · apply dpTails <;> definable
  suffices Q j by
    obtain ⟨z,h,g⟩ := this
    rwa [h]
  apply induction_on j d
  · exact ⟨stack f p i,by rw [add_zero],tailsZero _⟩
  · rintro k ⟨z,h,g⟩
    refine ⟨_,rfl,?_⟩
    rw [add_succ,stackNext]
    unfold push
    rw [tailsPair,h]
    exact g

noncomputable def tree (f : Raw.A) (p i : M) := hd (stack f p i)

theorem atFoldP (a b f : Raw.A) (x : M) :
    eval (.foldP a b f) x = tree f (eval a x) (eval b x) := by
  unfold Raw.A.foldP tree
  rw [atHd,atPrim,atLit,stackAgrees]

private theorem rewind (f : Raw.A) (p : M) (l : le j i) :
    tails (stack f p i) (sub i j) = stack f p j := by
  have e : ∃ k, i = add j k := by
    rcases l with a|rfl
    · obtain ⟨k,z⟩ := lt_iff_add.mp a
      exact ⟨_,z⟩
    · exact ⟨_,(add_zero _).symm⟩
  obtain ⟨k,rfl⟩ := e
  rw [subAdd,access]

theorem treeZero (f : Raw.A) (p : M) : tree f p (num 0) = num 0 := by
  unfold tree stack
  rw [iterZero,numCons,hdPair]

theorem treeStep (f : Raw.A) (p : M) (h : x ≠ num 0) :
    tree f p x = eval f (pair p (pair x (pair
      (tree f p (left x)) (tree f p (right x))))) := by
  obtain ⟨i,rfl⟩ := (zero_or_succ x).resolve_left h
  unfold tree
  rw [stackNext]
  unfold push
  rw [hdPair,rewind f p (leftLe i),rewind f p (rightLe i)]

#print axioms treeStep
#print axioms access
#print axioms atFoldP
end LTF.TOP3.Run
