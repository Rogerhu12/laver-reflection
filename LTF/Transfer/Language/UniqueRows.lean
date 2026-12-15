import LTF.Transfer.Language.Emit
import LTF.A.TapeJoin

/-! Every cited line can itself be the conclusion of a tape. In
particular the premises in the last instruction have full proofs,
even when the indices in the original tape are nonstandard. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M]

namespace Decode

def ValueAt (h t z f : M) := Sequence.Prov Gate (H.pack 0 [h,t,z,f])

def FormulaRow (h p f : M) :=
  MatRow (values (Sequence.Prov Gate)) h p f ∨
  ∃ u g, Answer (S h) u g ∧
    ((p = A.Model.node 13 (num 0) u ∧ f = Source.allS h (Source.impS (Graph.natZ h (S h)) g)) ∨
      (p = A.Model.node 14 (num 0) u ∧ f = Graph.binder h g))

variable [IsPA M] {B l c r h t z f : M}

private theorem written (a : Sequence.Good Gate B l c) (s : Sequence.Seen B c l r) :
    Gate (Sequence.Seen B c l) r := by
  obtain ⟨i,hi,d⟩ := s
  obtain ⟨v,e,k⟩ := a.2.2 i hi
  rw [d.unique e]
  refine gateMono ?_ v k
  rintro x ⟨j,m,w⟩
  exact ⟨j,lt_trans m hi,w⟩

private theorem repeatLine (a : Sequence.Good Gate B l c) (s : Sequence.Seen B c l r) :
    Sequence.Prov Gate r := by
  have k := written a s
  obtain ⟨_,_,d⟩ := s
  exact a.finish gateMono d.1 k

theorem lastGate (e : Sequence.Prov Gate r) : Gate (Sequence.Prov Gate) r := by
  obtain ⟨B,l,c,a,i,m,_,d⟩ := e
  exact gateMono (fun _ s => repeatLine a s) r (written a ⟨i,m,d⟩)

private theorem pair_eq {x y u v : M} : pair x y = pair u v ↔ x = u ∧ y = v :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem valueRow (a : ValueAt h t z f) :
    ValRow (values (Sequence.Prov Gate)) h t z f := by
  rcases lastGate a with ⟨_,_,_,_,e,_,v⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;>
    simp [H.pack,pair_eq,num_inj] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  exact v

theorem formulaRow (a : Answer h t f) : FormulaRow h t f := by
  rcases lastGate a with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,e,v⟩ | ⟨_,_,_,e,v⟩ <;>
    simp [H.pack,pair_eq,num_inj] at e
  · obtain ⟨rfl,rfl,rfl⟩ := e
    exact .inl v
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact .inr v

end Decode
#print axioms Decode.lastGate
end LTF.B.FromTape.Translate.Language
