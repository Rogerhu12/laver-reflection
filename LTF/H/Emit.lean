import LTF.H.Rows
import LTF.A.SubSupport

/-! # Converting substitution rows to supported judgments

At a fixed assignment, a numeral row can be used at every internal depth.
Term and matrix rows carry their own depth and their exact result. Combining
two premises joins their supports before inserting the parent judgment. -/

namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

def Supports (a : M) (R : Prior M) : Prop :=
  (∀ b j t, R 0 [b,j,t] → Drops b j t) ∧
  (∀ v t, R 1 [v,t] → ∀ d, Inst.Cert a (num 0) v d t) ∧
  (∀ d x y, R 2 [a,d,x,y] → Inst.Cert a (num 1) x d y) ∧
  (∀ d x y, R 3 [a,d,x,y] → Inst.Cert a (num 2) x d y)

variable [IsPA M] {a v t d x y : M} {R : Prior M}

theorem Supports.numeral (ih : Supports a R) (st : NumeralStep R v t) (d : M) :
    Inst.Cert a (num 0) v d t := by
  rcases st with h | ⟨i,z,hv,ht,ref⟩
  · exact Inst.emit (Inst.leaf a) (.inl ⟨rfl,.inl h⟩)
  · obtain ⟨s,hs,m⟩ := ih.2.1 i z ref d
    exact Inst.emit hs (.inl ⟨rfl,.inr ⟨i,z,hv,ht,m⟩⟩)

private theorem Supports.get (ih : Supports a R) {j b : M} (ref : R 0 [a,j,pair v b]) :
    Gets a j v := by
  have h := ih.1 _ _ _ ref
  exact ⟨b, lt_of_lt_of_le (snd_lt_pair v b) (lt_succ.mp h.2.1), h⟩

theorem Supports.term (ih : Supports a R) (st : TermRow R a d x y) :
    Inst.Cert a (num 1) x d y := by
  rcases st with ⟨i,hx,h⟩ | h | ⟨u,w,hx,hy,ref⟩ | ⟨u,v,w,z,hu,hv,k,hk,rfl,rfl⟩
  · rcases h with h | ⟨j,v,hi,⟨b,ref⟩,value⟩
    · exact Inst.emit (Inst.leaf a) (.inr (.inl ⟨rfl,.inl ⟨i,hx,.inl h⟩⟩))
    · obtain ⟨s,hs,m⟩ := ih.2.1 _ _ value d
      exact Inst.emit hs (.inr (.inl ⟨rfl,.inl ⟨i,hx,.inr ⟨j,v,hi,ih.get ref,m⟩⟩⟩))
  · exact Inst.emit (Inst.leaf a) (.inr (.inl ⟨rfl,.inr (.inl h)⟩))
  · obtain ⟨s,hs,m⟩ := ih.2.2.1 _ _ _ ref
    exact Inst.emit hs (.inr (.inl ⟨rfl,.inr (.inr (.inl ⟨u,w,hx,hy,m⟩))⟩))
  · refine Inst.emitTwo (j := 0) (r := 1) (ih.2.2.1 _ _ _ hu)
      (by rw [add_zero]; exact ih.2.2.1 _ _ _ hv) ?_
    intro s h
    refine .inr (.inl ⟨rfl,.inr (.inr (.inr ?_))⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem Supports.bd (ih : Supports a R) (st : BdStep R a d x y) :
    Inst.Cert a (num 2) x d y := by
  rcases st with h | ⟨u,v,w,z,h⟩
  · exact Inst.emit (Inst.leaf a) (.inr (.inr ⟨rfl,.inl h⟩))
  rcases h with ⟨⟨k,hk,rfl,rfl⟩,hu,hv⟩ | ⟨⟨k,hk,rfl,rfl⟩,hu,hv⟩ |
    ⟨⟨k,hk,rfl,rfl⟩,hu,hv⟩
  · refine Inst.emitTwo (j := 0) (r := 1) (ih.2.2.1 _ _ _ hu)
      (by rw [add_zero]; exact ih.2.2.1 _ _ _ hv) ?_
    intro s t
    refine .inr (.inr ⟨rfl,.inr ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inl t
    · exact .inr (.inl t)
  · refine Inst.emitTwo (j := 0) (r := 2) (ih.2.2.2 _ _ _ hu)
      (by rw [add_zero]; exact ih.2.2.2 _ _ _ hv) ?_
    intro s t
    refine .inr (.inr ⟨rfl,.inr (.inr (.inr ?_))⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inl t
    · exact .inr (.inl t)
  · refine Inst.emitTwo (j := 1) (ih.2.2.1 _ _ _ hu) (ih.2.2.2 _ _ _ hv) ?_
    intro s t
    refine .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr ?_))))⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inl t
    · exact .inr t

end LTF.H
