import LTF.Transfer.Language.Check
import LTF.A.TapeJoin
import LTF.A.FormationInduction

/-! Each translation row uses at most two earlier rows. The joined
proof tapes and the positions of their digits all live in the model. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M]

theorem gateMono : Sequence.Monotone (Gate (M := M)) := by
  intro P Q f r a
  rcases a with ⟨h,t,z,g,e,l,v⟩|⟨h,p,g,e,m⟩|⟨h,p,g,e,u,k,d,w⟩
  · refine .inl ⟨h,t,z,g,e,l,?_⟩
    rcases v with x|x|⟨u,k,b,d,w⟩|⟨u,v,k,n,b,d,w⟩
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl ⟨u,k,b,f _ d,w⟩))
    exact .inr (.inr (.inr ⟨u,v,k,n,f _ b,f _ d,w⟩))
  · refine .inr (.inl ⟨h,p,g,e,?_⟩)
    rcases m with x|⟨u,v,k,n,b⟩
    · exact .inl x
    refine .inr ⟨u,v,k,n,?_⟩
    rcases b with ⟨a,d,w⟩|⟨a,d,w⟩|⟨a,d,w⟩
    · exact .inl ⟨f _ a,f _ d,w⟩
    · exact .inr (.inl ⟨f _ a,f _ d,w⟩)
    exact .inr (.inr ⟨f _ a,f _ d,w⟩)
  exact .inr (.inr ⟨h,p,g,e,u,k,f _ d,w⟩)

def Term (t h : M) := ∀ z, ¬ lt z h → ∃ f, Sequence.Prov Gate (H.pack 0 [h,t,z,f])
def Formula (p h : M) := ∃ f, Answer h p f

theorem termDef : Definable₂ (Term (M := M)) := by
  unfold Definable₂ Term
  apply dp_all
  apply dp_imp
  · exact dp_not (dp_lt (dt_var 0) (dt_var 2))
  apply dp_ex
  exact app₁ gateDef (dt_pair (dt_const (num 0)) (dt_pair (dt_var 3)
    (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))))

theorem formulaDef : Definable₂ (Formula (M := M)) := by
  unfold Definable₂ Formula Answer
  apply dp_ex
  exact app₁ gateDef (dt_pair (dt_const (num 1))
    (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0))))))

variable [IsPA M] {h t x y : M}

private theorem more {z : M} (a : ¬ lt z h) : ¬ lt (S z) h :=
  fun l => a (lt_trans (lt_succ_self _) l)

theorem variableTerm (a : lt x h) : Term (A.Model.node 0 x (num 0)) h := by
  intro z l
  obtain ⟨j,e⟩ := lt_iff_add.mp a
  refine ⟨Source.equal z j,Sequence.emit gateMono (.inl ⟨_,_,_,_,rfl,l,.inl ⟨x,j,rfl,?_,rfl⟩⟩)⟩
  rw [e,add_succ]

theorem zeroTerm (h : M) : Term (A.Model.node 1 (num 0) (num 0)) h := by
  intro z l
  exact ⟨emptyAt z,Sequence.emit gateMono (.inl ⟨_,_,_,_,rfl,l,.inr (.inl ⟨rfl,rfl⟩)⟩)⟩

theorem nextTerm (a : Term t h) : Term (A.Model.node 2 t (num 0)) h := by
  intro z l
  obtain ⟨g,v⟩ := a (S z) (more l)
  exact ⟨Graph.nextValue z g,Sequence.emitOne gateMono v
    (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inl ⟨t,g,rfl,rfl,rfl⟩))⟩)⟩

theorem binaryTerm (a : Term x h) (b : Term y h) {k : Nat} (d : k = 3 ∨ k = 4 ∨ k = 5) :
    Term (A.Model.node k x y) h := by
  intro z l
  obtain ⟨g,v⟩ := a (S z) (more l)
  obtain ⟨u,w⟩ := b (S (S z)) (more (more l))
  rcases d with rfl|rfl|rfl
  · exact ⟨Graph.binaryValue Graph.addZ z g u,Sequence.emitTwo gateMono v w
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr ⟨x,y,g,u,.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩))⟩)⟩
  · exact ⟨Graph.binaryValue Graph.mulZ z g u,Sequence.emitTwo gateMono v w
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr ⟨x,y,g,u,.inl rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩)⟩
  exact ⟨Graph.binaryValue Graph.powZ z g u,Sequence.emitTwo gateMono v w
    (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr ⟨x,y,g,u,.inl rfl,.inr rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))⟩)⟩

#print axioms binaryTerm
end LTF.B.FromTape.Translate.Language
