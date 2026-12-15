import LTF.Transfer.Language.UniqueRows
import LTF.A.DefTerm

/-! The index of a constructor is a fixed tag. Its arguments and every
depth, including the slot where the resulting value is stored, range
over the arithmetic model. -/
namespace LTF.B.FromTape.Translate.Language.Decode
open LTF.A.Model
variable {M : Type} [Ops M] {h t z f f' x y : M}

private inductive TermHead (h z x y : M) : Nat → M → Prop where
  | lookup (j : M) (e : S (add x j) = h) : TermHead h z x y 0 (Source.equal z j)
  | zero : TermHead h z x y 1 (emptyAt z)
  | succ {g : M} (a : ValueAt h x (S z) g) : TermHead h z x y 2 (Graph.nextValue z g)
  | plus {g l : M} (a : ValueAt h x (S z) g) (b : ValueAt h y (S (S z)) l) :
      TermHead h z x y 3 (Graph.binaryValue Graph.addZ z g l)
  | times {g l : M} (a : ValueAt h x (S z) g) (b : ValueAt h y (S (S z)) l) :
      TermHead h z x y 4 (Graph.binaryValue Graph.mulZ z g l)
  | power {g l : M} (a : ValueAt h x (S z) g) (b : ValueAt h y (S (S z)) l) :
      TermHead h z x y 5 (Graph.binaryValue Graph.powZ z g l)

private def Determined (h t : M) :=
  ∀ z f f', ValueAt h t z f → ValueAt h t z f' → f = f'

private theorem determinedDef (h : M) : Definable (Determined h) := by
  unfold Definable Determined
  apply dp_all
  apply dp_all
  apply dp_all
  have d (i : Fin 4) : DP (fun e : Fin 4 → M => ValueAt h (e 3) (e 2) (e i)) :=
    app₁ gateDef (dt_pair (dt_const (num 0)) (dt_pair (dt_const h)
      (dt_pair (dt_var 3) (dt_pair (dt_var 2) (dt_pair (dt_var i) (dt_const (num 0)))))))
  exact dp_imp (d 1) (dp_imp (d 0) (dp_eq (dt_var 1) (dt_var 0)))

variable [IsPA M]

private theorem termHead (line : ValueAt h t z f) :
    ∃ k x y, t = A.Model.node k x y ∧ TermHead h z x y k f := by
  rcases valueRow line with ⟨i,j,e,s,rfl⟩ | ⟨e,rfl⟩ | ⟨u,g,e,v,rfl⟩ |
    ⟨u,v,g,l,a,b,⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩⟩
  · exact ⟨0,i,num 0,e,.lookup j s⟩
  · exact ⟨1,num 0,num 0,e,.zero⟩
  · exact ⟨2,u,num 0,e,.succ v⟩
  · exact ⟨3,u,v,e,.plus a b⟩
  · exact ⟨4,u,v,e,.times a b⟩
  exact ⟨5,u,v,e,.power a b⟩

private theorem termAgree {k : Nat} (a : TermHead h z x y k f)
    (b : TermHead h z x y k f') (left : Determined h x) (right : Determined h y) : f = f' := by
  cases a with
  | lookup j e =>
    cases b with
    | lookup i d => exact congrArg (Source.equal z) (add_left_cancel (succ_inj (e.trans d.symm)))
  | zero => cases b; rfl
  | succ p =>
    cases b with
    | succ q => exact congrArg (Graph.nextValue z) (left _ _ _ p q)
  | plus p q =>
    cases b with
    | plus u v => rw [left _ _ _ p u,right _ _ _ q v]
  | times p q =>
    cases b with
    | times u v => rw [left _ _ _ p u,right _ _ _ q v]
  | power p q =>
    cases b with
    | power u v => rw [left _ _ _ p u,right _ _ _ q v]

theorem ValueAt.unique (a : ValueAt h t z f) (b : ValueAt h t z f') : f = f' := by
  suffices d : Determined h t from d _ _ _ a b
  apply strong_induction_on t (determinedDef h)
  intro u ih i g g' p q
  obtain ⟨k,x,y,e,v⟩ := termHead p
  obtain ⟨k',x',y',e',w⟩ := termHead q
  obtain ⟨rfl,rfl,rfl⟩ := LTF.A.Model.node_inj (e.symm.trans e')
  subst u
  exact termAgree v w (ih _ (LTF.A.Model.node_left ..)) (ih _ (LTF.A.Model.node_right ..))

#print axioms ValueAt.unique
end LTF.B.FromTape.Translate.Language.Decode
