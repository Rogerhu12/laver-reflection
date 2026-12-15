import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseGrowth

/-! Monotonicity and domination of the index are internal consequences
of the local row inequalities. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t μ i j γ ν γ' ν' : X} {a b c d : Nat}

namespace Growth
variable (h : Growth r S t)
include h

theorem strict (B : Base r) (ord : Ordinal r t) (l : r i j) (mj : r j t)
    (e : Coordinate r S i γ ν) (k : Coordinate r S j γ' ν') :
    r γ γ' ∧ r ν ν' := by
  obtain ⟨p,o⟩ := h.law _ _ _ (ord.1 j mj i l) e
  obtain ⟨q,g⟩ := h.law _ _ _ mj k
  have low := h.later _ _ _ _ _ _ l mj e k
  refine ⟨low _ p,?_⟩
  rcases B.ordLe o.1.1 (g.1.1.down q) low with eq|lt
  · rwa [eq]
  exact g.1.1.1 γ' q ν lt

theorem index (B : Base r) (ord : Ordinal r t) (mi : r i t) (e : Coordinate r S i γ ν) :
    Sub r i γ := by
  let Q := fun j => ∃ a b, Coordinate r S j a b ∧ ¬ Sub r j a
  have dp : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (coordinatePure S (.wk (.wk .root)) (.wk .top) .top)
      (.neg (Base.subPure (.wk (.wk .root)) (.wk .top)))
  apply Classical.byContradiction
  intro n
  obtain ⟨j,mj,⟨v,w,k,bad⟩,first⟩ := B.toSets.least dp ord.1 ⟨i,mi,γ,ν,e,n⟩
  apply bad
  intro a l
  have ma := ord.1 j mj a l
  obtain ⟨x,y,p⟩ := h.total a ma
  obtain ⟨m,o⟩ := h.law _ _ _ ma p
  have sub : Sub r a x := Classical.byContradiction (fun z => first a l ⟨x,y,p,z⟩)
  apply h.later _ _ _ _ _ _ l mj p k
  rcases B.ordLe (ord.down ma) (o.1.1.down m) sub with eq|q
  · rwa [eq]
  exact o.1.1.1 _ m _ q

theorem indexNu (B : Base r) (ord : Ordinal r t) (mi : r i t) (e : Coordinate r S i γ ν) :
    r i ν := by
  obtain ⟨m,o⟩ := h.law _ _ _ mi e
  rcases B.ordLe (ord.down mi) (o.1.1.down m) (h.index B ord mi e) with eq|q
  · rwa [eq]
  exact o.1.1.1 _ m _ q

end Growth
#print axioms Growth.indexNu
end LTF.CHOICE.Syntax
