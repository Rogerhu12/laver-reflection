import LTF.RULES.RawFree

/-! Formation and free-name closure used to synchronize completions.
Every formula and every variable remains an element of the PA model. -/
namespace LTF.RULES.DistFresh
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF Absent)

variable {M : Type} [Ops M] [IsPA M]

def Fresh (x c : M) := WF c ∧ Absent x c

private theorem tagApart {u v : M} (i j : Nat) (ne : i ≠ j) :
    pair (num i) u ≠ pair (num j) v :=
  fun eq => ne (num_inj.mp (pair_inj eq).1)

theorem wfNegChild {a : M} (wf : WF (negCode a)) : WF a := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,hi⟩ | ⟨eq,_,_⟩ | ⟨eq,_⟩
  · exact (tagApart 2 0 (by decide) eq).elim
  · exact (tagApart 2 1 (by decide) eq).elim
  · have child : a = i := (pair_inj (pair_inj eq).2).1
    rw [child]
    exact hi
  · exact (tagApart 2 3 (by decide) eq).elim
  · exact (tagApart 2 4 (by decide) eq).elim

theorem wfImpChildren {a d : M} (wf : WF (atom 3 a d)) : WF a ∧ WF d := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,hi,hj⟩ | ⟨eq,_⟩
  · exact (tagApart 3 0 (by decide) eq).elim
  · exact (tagApart 3 1 (by decide) eq).elim
  · exact (tagApart 3 2 (by decide) eq).elim
  · have children := pair_inj (pair_inj eq).2
    have right : d = j := (pair_inj children.2).1
    rw [children.1,right]
    exact ⟨hi,hj⟩
  · exact (tagApart 3 4 (by decide) eq).elim

theorem defined (x : M) : Definable (Fresh x) := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  unfold Definable Fresh WF Absent
  apply dp_and
  · apply app₂ dw
    · apply dt_var
    · apply dt_const
  · apply app₂ df
    · apply dt_pair
      · apply dt_const
      · apply dt_var
    · apply dt_const

theorem shape {x c : M} (h : Fresh x c) :
    Free.Leaf c ∨ (∃ a, c = negCode a) ∨ ∃ a d, c = atom 3 a d := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases h.1
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,_,_⟩ | ⟨eq,_⟩
  · exact .inl ⟨i,j,.inl eq⟩
  · exact .inl ⟨i,j,.inr (.inl eq)⟩
  · exact .inr (.inl ⟨i,eq⟩)
  · exact .inr (.inr ⟨i,j,eq⟩)
  · exact .inl ⟨i,j,.inr (.inr eq)⟩

theorem underNeg {x a : M} (h : Fresh x (negCode a)) : Fresh x a :=
  ⟨wfNegChild h.1,RawTree.absentNeg h.2⟩

theorem underImp {x a d : M} (h : Fresh x (atom 3 a d)) : Fresh x a ∧ Fresh x d :=
  let wf := wfImpChildren h.1
  let absent := RawTree.absentImp h.2
  ⟨⟨wf.1,absent.1⟩,⟨wf.2,absent.2⟩⟩

#print axioms defined
#print axioms underImp
end LTF.RULES.DistFresh
