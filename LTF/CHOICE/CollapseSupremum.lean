import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseGrowthRows

/-! All ordinal fields lie in the same transitive cover of the
history, which suffices for separating their supremum. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t μ i j γ ν γ' ν' : X} {a b c d : Nat}

private theorem pairMembers {u x y p : X} (cl : Closed r u) (m : r p u)
    (op : OP r x y p) : r x u ∧ r y u := by
  obtain ⟨_,b,_,h,e⟩ := op
  have mb := cl p m b ((e b).mpr (.inr rfl))
  exact ⟨cl b mb x ((h x).mpr (.inl rfl)),cl b mb y ((h y).mpr (.inr rfl))⟩

theorem Coordinate.cover {u : X} (e : Coordinate r S i γ ν) (cl : Closed r u)
    (m : r S u) : r ν u := by
  obtain ⟨d,k,l,p,b,g,z,⟨w,mw,o⟩,x,y,⟨a,c,_,v,f⟩,_,q⟩ := e
  have mz := (pairMembers cl (cl _ m _ mw) o).2
  have mx := (pairMembers cl mz q).1
  have mc := (pairMembers cl mx f).2
  exact (pairMembers cl mc v).1

theorem supremumExists (B : Base r) (S t : X) : ∃ μ, Supremum r S t μ := by
  obtain ⟨u,m,cl⟩ := B.rows.cover S
  let Q := fun x => ∃ i γ ν, r i t ∧ Coordinate r S i γ ν ∧ r x ν
  have dp : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk (.wk .top)) (.param t))
      (.both (coordinatePure S (.wk (.wk .top)) (.wk .top) .top)
        (.mem (.wk (.wk (.wk .root))) .top))
  obtain ⟨μ,h⟩ := B.sep _ dp u
  refine ⟨μ,?_⟩
  intro x
  apply (h x).trans
  refine ⟨And.right,fun k => ⟨?_,k⟩⟩
  obtain ⟨_,_,_,_,e,n⟩ := k
  exact cl _ (e.cover cl m) _ n

namespace Supremum
variable (s : Supremum r S t μ) (h : Growth r S t)
include s h

theorem covers (B : Base r) (ord : Ordinal r t) : Sub r t μ := by
  intro i m
  obtain ⟨γ,ν,e⟩ := h.total i m
  exact (s i).mpr ⟨i,γ,ν,m,e,h.indexNu B ord m e⟩

theorem earlier (B : Base r) (lim : Limit r t) (m : r i t) (e : Coordinate r S i γ ν) :
    r ν μ := by
  obtain ⟨j,mj,l⟩ := lim.2.2 i m
  obtain ⟨x,y,k⟩ := h.total j mj
  exact (s ν).mpr ⟨j,x,y,mj,k,(h.strict B lim.1 l mj e k).2⟩

theorem ordinal (B : Base r) : Ordinal r μ := by
  have old {x : X} (m : r x μ) : Ordinal r x := by
    obtain ⟨i,a,b,k,e,l⟩ := (s x).mp m
    exact (h.law _ _ _ k e).2.1.1.down l
  refine ⟨?_,fun _ m => (old m).1,fun _ _ m n => B.compareOrd (old m) (old n)⟩
  intro x m y n
  obtain ⟨i,a,b,k,e,l⟩ := (s x).mp m
  exact (s y).mpr ⟨i,a,b,k,e,(h.law _ _ _ k e).2.1.1.1 _ l _ n⟩

theorem limit (B : Base r) (lim : Limit r t) : Limit r μ := by
  refine ⟨s.ordinal h B,fun e => lim.2.1 (fun i m => e i (s.covers h B lim.1 i m)),?_⟩
  intro x m
  obtain ⟨i,a,b,k,e,l⟩ := (s x).mp m
  exact ⟨b,s.earlier h B lim k e,l⟩

end Supremum
#print axioms supremumExists
#print axioms Supremum.limit
end LTF.CHOICE.Syntax
