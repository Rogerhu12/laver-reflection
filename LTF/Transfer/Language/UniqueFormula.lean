import LTF.Transfer.Language.UniqueTerm

/-! Formula instructions determine the two subcodes and the depth at
which each is read. This includes the two unrestricted binders. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M] {h p q q' x y : M}

namespace Decode

private inductive FormHead (h x y : M) : Nat → M → Prop where
  | equal {g l : M} (a : ValueAt h x h g) (b : ValueAt h y (S h) l) :
      FormHead h x y 6 (atom h g l Source.equal)
  | less {g l : M} (a : ValueAt h x h g) (b : ValueAt h y (S h) l) :
      FormHead h x y 7 (atom h g l Source.member)
  | imp {g l : M} (a : Answer h x g) (b : Answer h y l) :
      FormHead h x y 8 (Source.impS g l)
  | conj {g l : M} (a : Answer h x g) (b : Answer h y l) :
      FormHead h x y 9 (Source.andS g l)
  | bot : FormHead h x y 10 (Source.negS (Source.allS h (Source.equal h h)))
  | boundedAll {g l : M} (a : ValueAt h x (S h) g) (b : Answer (S h) y l) :
      FormHead h x y 11 (Graph.univ h g l)
  | boundedEx {g l : M} (a : ValueAt h x (S h) g) (b : Answer (S h) y l) :
      FormHead h x y 12 (Graph.exist h g l)
  | all {g : M} (a : Answer (S h) y g) :
      FormHead h x y 13 (Source.allS h (Source.impS (Graph.natZ h (S h)) g))
  | ex {g : M} (a : Answer (S h) y g) :
      FormHead h x y 14 (Graph.binder h g)

private def Single (p : M) := ∀ h q q', Answer h p q → Answer h p q' → q = q'

private theorem singleDef : Definable (Single (M := M)) := by
  unfold Definable Single
  apply dp_all
  apply dp_all
  apply dp_all
  have d (i : Fin 4) : DP (fun e : Fin 4 → M => Answer (e 2) (e 3) (e i)) :=
    app₁ gateDef (dt_pair (dt_const (num 1)) (dt_pair (dt_var 2)
      (dt_pair (dt_var 3) (dt_pair (dt_var i) (dt_const (num 0))))))
  exact dp_imp (d 1) (dp_imp (d 0) (dp_eq (dt_var 1) (dt_var 0)))

variable [IsPA M]

private theorem formHead (a : Answer h p q) :
    ∃ k x y, p = A.Model.node k x y ∧ FormHead h x y k q := by
  rcases formulaRow a with m | ⟨u,g,b,⟨e,rfl⟩ | ⟨e,rfl⟩⟩
  · rcases m with ⟨e,rfl⟩ | ⟨u,v,g,l,
      ⟨b,c,⟨e,rfl⟩ | ⟨e,rfl⟩⟩ |
      ⟨b,c,⟨e,rfl⟩ | ⟨e,rfl⟩⟩ |
      ⟨b,c,⟨e,rfl⟩ | ⟨e,rfl⟩⟩⟩
    · exact ⟨10,num 0,num 0,e,.bot⟩
    · exact ⟨6,u,v,e,.equal b c⟩
    · exact ⟨7,u,v,e,.less b c⟩
    · exact ⟨8,u,v,e,.imp b c⟩
    · exact ⟨9,u,v,e,.conj b c⟩
    · exact ⟨11,u,v,e,.boundedAll b c⟩
    exact ⟨12,u,v,e,.boundedEx b c⟩
  · exact ⟨13,num 0,u,e,.all b⟩
  exact ⟨14,num 0,u,e,.ex b⟩

private theorem formAgree {k : Nat} (a : FormHead h x y k q)
    (b : FormHead h x y k q') (left : Single x) (right : Single y) : q = q' := by
  cases a with
  | equal c d =>
    cases b with
    | equal u v => rw [c.unique u,d.unique v]
  | less c d =>
    cases b with
    | less u v => rw [c.unique u,d.unique v]
  | imp c d =>
    cases b with
    | imp u v => rw [left _ _ _ c u,right _ _ _ d v]
  | conj c d =>
    cases b with
    | conj u v => rw [left _ _ _ c u,right _ _ _ d v]
  | bot => cases b; rfl
  | boundedAll c d =>
    cases b with
    | boundedAll u v => rw [c.unique u,right _ _ _ d v]
  | boundedEx c d =>
    cases b with
    | boundedEx u v => rw [c.unique u,right _ _ _ d v]
  | all c =>
    cases b with
    | all u => rw [right _ _ _ c u]
  | ex c =>
    cases b with
    | ex u => rw [right _ _ _ c u]

theorem single (p : M) : ∀ h q q', Answer h p q → Answer h p q' → q = q' := by
  apply strong_induction_on p singleDef
  intro t ih i f f' a b
  obtain ⟨k,x,y,e,v⟩ := formHead a
  obtain ⟨k',x',y',e',w⟩ := formHead b
  obtain ⟨rfl,rfl,rfl⟩ := LTF.A.Model.node_inj (e.trans e'.symm)
  subst t
  exact formAgree v w (ih _ (LTF.A.Model.node_left ..)) (ih _ (LTF.A.Model.node_right ..))

theorem noBlock (a : Answer h (A.Model.node 15 x y) q) : False := by
  obtain ⟨k,u,v,e,b⟩ := formHead a
  have d : 15 = k := (LTF.A.Model.node_inj e).1
  subst k
  cases b

end Decode

variable [IsPA M]

theorem Answer.unique (a : Answer h p q) (b : Answer h p q') : q = q' :=
  Decode.single p h q q' a b

theorem Answer.notBlock (a : Answer h p q) (x : M) : p ≠ A.Model.node 15 x (num 0) := by
  intro e
  subst p
  exact Decode.noBlock a

#print axioms Answer.unique
#print axioms Answer.notBlock
end LTF.B.FromTape.Translate.Language
