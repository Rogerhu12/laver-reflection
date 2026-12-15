import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseOrdinalCode

/-! The least index of disagreement cannot be mapped to a longer
or a shorter segment of the represented relation. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem Represents.prev (h : Represents r f W) (m : Injects r f a b)
    (e : Reads r f i x) (v : Reads r W y x) (ne : y ≠ x) :
    ∃ j, r j i ∧ Reads r f j y := by
  obtain ⟨j,k,p,q,l⟩ := (h _ _).mp v
  rw [m.2 k i _ q e] at l
  rcases l with rfl|lt
  · exact (ne (single m.1 p e)).elim
  exact ⟨j,lt,p⟩

theorem Represents.back (h : Represents r f W) (k : Represents r g W)
    (m : Injects r f a b) (n : Injects r g c b) (oc : Ordinal r c)
    (e : Reads r f i x) (q : Reads r g j x) (l : r i j) (irr : ¬ r i i) :
    ∃ u y, r u i ∧ Reads r f u y ∧ Reads r g i y := by
  obtain ⟨y,p,_⟩ := n.1.2.1 i (oc.1 _ (inDomain n.1 q) _ l)
  have ne : y ≠ x := by
    rintro rfl
    exact irr (by rw [n.2 j i _ q p] at l; exact l)
  have v := (k y x).mpr ⟨i,j,p,q,.inr l⟩
  obtain ⟨u,t,w⟩ := h.prev m e v ne
  exact ⟨u,y,t,w,p⟩

theorem Represents.agree (h : Represents r f W) (k : Represents r g W)
    (m : Injects r f a b) (n : Injects r g c b) (B : Base r)
    (oa : Ordinal r a) (oc : Ordinal r c)
    (e : Reads r f i x) (q : Reads r g j x) : i = j := by
  let R := fun i => ∃ j x, Reads r f i x ∧ Reads r g j x ∧ ¬ i = j
  have d : TypedPure r id R := by
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk (.wk .root)) .top)
      (.both (TypedPure.reads (.param g) (.wk .top) .top) (.neg (.eq (.wk (.wk .root)) (.wk .top))))
  apply Classical.byContradiction
  intro diff
  obtain ⟨u,mu,⟨v,y,o,p,ne⟩,first⟩ := B.toSets.least d oa.1 ⟨i,inDomain m.1 e,j,x,e,q,diff⟩
  have mv := inDomain n.1 p
  rcases B.compareOrd (oa.down mu) (oc.down mv) with eq|l|l
  · exact ne eq
  · obtain ⟨z,w,t,r',s⟩ := h.back k m n oc o p l (B.ir _)
    exact first z t ⟨u,w,r',s,fun e => B.ir u (e ▸ t)⟩
  obtain ⟨z,w,t,r',s⟩ := k.back h n m oa p o l (B.ir _)
  exact first v l ⟨z,w,s,r',fun e => B.ir v (e.symm ▸ t)⟩

#print axioms Represents.agree
end LTF.CHOICE.Collapse.Hartogs
