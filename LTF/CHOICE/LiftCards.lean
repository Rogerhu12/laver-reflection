import LTF.CHOICE.Scope
import LTF.CHOICE.LiftImageCut
import LTF.CHOICE.CollapseRange
import LTF.CHOICE.CollapseRecovery

/-! A column whose readings are dense and consistent at common
strengthenings yields an injection in the total extension. The
relation used to take the first occurrence is a set of that model. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

structure Cards (P : Poset r) (d b : X) (R : X → X → X → Prop) : Prop where
  pure : Formula₃ r R
  dense : ∀ x, r x b → ∀ p : P.Cond, ∃ q, P.order.le q p ∧ ∃ i, r i d ∧ R q.val i x
  unique : ∀ p q t : P.Cond, P.order.le t p → P.order.le t q →
    ∀ i x y, R p.val i x → R q.val i y → x = y

namespace Cards
variable {R : X → X → X → Prop} (h : Cards P d b R)

include h

theorem read (S : Base r) (C : P.Context H) :
    ∃ f, ∀ u v, Reads C.mem f u v ↔
      ∃ p : P.Cond, ∃ i x, H p ∧ r i d ∧ r x b ∧ R p.val i x ∧
        C.check S i = u ∧ C.check S x = v := by
  obtain ⟨t,l,k⟩ := checkBound S P d b
  let A := fun p u v => ∃ i x, r i d ∧ r x b ∧ R p i x ∧
    P.checkName S i = u ∧ P.checkName S x = v
  have dp : Formula₃ r A := by
    intro Δ instScope p u v hp hu hv
    unfold A
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param d)) (.both (.mem .top (.param b))
      (.both (h.pure (.wk (.wk hp)) (.wk .top) .top)
        (.both (P.checkDef S (.wk .top) (.wk (.wk hu)))
          (P.checkDef S .top (.wk (.wk hv))))))
  have bound (p u v : X) (a : A p u v) : r u t ∧ r v t := by
    obtain ⟨i,x,e,f,_,rfl,rfl⟩ := a
    exact ⟨l i e,k x f⟩
  obtain ⟨f,g⟩ := relationName C S.toSets dp t bound
  refine ⟨f,?_⟩
  intro u v
  apply (g u v).trans
  constructor
  · rintro ⟨p,hp,_,_,⟨i,x,a,m,w,rfl,rfl⟩,e,z⟩
    exact ⟨p,i,x,hp,a,m,w,e,z⟩
  rintro ⟨p,i,x,hp,a,m,w,e,z⟩
  exact ⟨p,hp,_,_,⟨i,x,a,m,w,rfl,rfl⟩,e,z⟩

theorem counted (S : Base r) (ord : Ordinal r d) (low : r d β) : Counted S P b β := by
  intro G C
  obtain ⟨f,g⟩ := h.read S C
  have dp : Collapse.Formula C.mem (Reads C.mem f) := by
    intro Δ instScope i y hi hy
    exact TypedPure.reads (.param f) hi hy
  suffices ∃ v, Collapse.Injects C.mem v (C.check S b) (C.check S d) by
    obtain ⟨v,k⟩ := this
    exact ⟨d,v,low,k⟩
  apply Collapse.firstAppearance (Poset.sets C S.toSets) (C.checkOrdinal S d ord) dp
  · intro z u v a e
    obtain ⟨p,i,x,m,_,_,l,r',h'⟩ := (g _ _).mp a
    obtain ⟨q,j,y,n,_,_,k,s,w⟩ := (g _ _).mp e
    obtain ⟨t,_,tp,tq⟩ := C.gen.meet m n
    rw [← C.checkInject S i j (r'.trans s.symm)] at k
    exact h'.symm.trans ((congrArg (C.check S) (h.unique p q t tp tq i x y l k)).trans w)
  intro z m
  obtain ⟨x,mx,rfl⟩ := (C.checkTrace S b z).mp m
  have pure : TypedPure r id (fun p => ∃ i, r i d ∧ R p i x) := by
    apply TypedPure.ex
    exact .both (.mem .top (.param d)) (h.pure (.wk .root) .top (.param x))
  obtain ⟨p,hp⟩ := C.gen.inhabited
  obtain ⟨q,hq,i,a,e⟩ := C.gen.meets (S.sep _ pure) hp (fun z _ => h.dense x mx z)
  exact ⟨_,((C.initial S).edge _ _).mp a,(g _ _).mpr ⟨q,i,x,hq,a,mx,e,rfl,rfl⟩⟩

end Cards
#print axioms Cards.counted
end LTF.CHOICE.Lift
