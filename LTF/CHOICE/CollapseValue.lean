import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseValuation

/-! Internal evaluation by recursion on names.  All witness graphs
needed for the immediate subnames are collected without selection. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X : Type} {r : X → X → Prop} {F f x : X}

def Has (r : X → X → Prop) (F a h : X) :=
  Good r F h ∧ ∃ b, Reads r h a b

theorem hasFormula (r : X → X → Prop) (F : X) : Formula r (Has r F) := by
  intro Γ instScope a h ha hh
  unfold Has
  apply TypedPure.both (goodPure F hh)
  apply TypedPure.ex
  exact TypedPure.reads (.wk hh) (.wk ha) .top

theorem gather (B : Base r) (prev : ∀ u p, Reads r x u p → ∃ v, Value r F u v) :
    ∃ f, Good r F f ∧ ∀ u p, Reads r x u p → ∃ v, Reads r f u v := by
  obtain ⟨t,mt,cl⟩ := B.rows.cover x
  obtain ⟨s,m⟩ := B.collect _ (hasFormula r F) t
  obtain ⟨g,h⟩ := B.sep _ (goodPure F .root) s
  obtain ⟨f,j⟩ := B.union g
  have inc {k} (mk : r k g) (a b : X) (e : Reads r k a b) : Reads r f a b := by
    obtain ⟨p,l,o⟩ := e
    exact ⟨p,(j p).mpr ⟨k,mk,l⟩,o⟩
  refine ⟨f,?_,?_⟩
  · rintro a b ⟨p,l,o⟩
    obtain ⟨k,mk,e⟩ := (j p).mp l
    exact ((h k).mp mk).2.includeEntry (inc mk) ⟨p,e,o⟩
  intro u p e
  obtain ⟨v,k,mk,l⟩ := prev u p e
  obtain ⟨w,mw,d,b,q⟩ := m _ (closedSubname cl mt e) ⟨k,mk,v,l⟩
  exact ⟨b,inc ((h _).mpr ⟨mw,d⟩) _ _ q⟩

theorem appendValue (B : Base r) (ok : Good r F f)
    (all : ∀ u p, Reads r x u p → ∃ v, Reads r f u v) :
    ∃ y, Value r F x y := by
  let Q := fun b => ∃ a p, Reads r x a p ∧ r p F ∧ Reads r f a b
  have dp : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param x) (.wk .top) .top)
      (.both (.mem .top (.param F)) (TypedPure.reads (.param f) (.wk .top) (.wk (.wk .root))))
  obtain ⟨t,m,cl⟩ := B.rows.cover f
  obtain ⟨y,c⟩ := B.sep _ dp t
  have hit {a p b} (e : Reads r x a p) (l : r p F) (k : Reads r f a b) : r b y := by
    apply (c b).mpr
    refine ⟨?_,a,p,e,l,k⟩
    obtain ⟨z,mz,u,v,_,d,o⟩ := k
    exact cl _ (cl _ (cl _ m _ mz) _ ((o v).mpr (.inr rfl))) _ ((d b).mpr (.inr rfl))
  obtain ⟨z,o⟩ := B.rows.op x y
  obtain ⟨s,h⟩ := B.rows.two z z
  obtain ⟨g,j⟩ := B.rows.join f s
  have inc (a b : X) (e : Reads r f a b) : Reads r g a b := by
    obtain ⟨w,l,q⟩ := e
    exact ⟨w,(j w).mpr (.inl l),q⟩
  refine ⟨y,g,?_,z,(j z).mpr (.inr ((h z).mpr (.inl rfl))),o⟩
  rintro a b ⟨w,l,q⟩
  rcases (j w).mp l with old|new
  · exact ok.includeEntry inc ⟨w,old,q⟩
  have eq := ((h w).mp new).elim id id
  subst w
  obtain ⟨rfl,rfl⟩ := op_unique o q
  constructor
  · intro u p e k
    obtain ⟨v,d⟩ := all u p e
    exact ⟨v,inc _ _ d,hit e k d⟩
  intro v mv
  obtain ⟨u,p,e,k,d⟩ := ((c _).mp mv).2
  exact ⟨u,p,e,k,inc _ _ d⟩

theorem existsValue (B : Base r) (F x : X) : ∃ y, Value r F x y := by
  have dp : Unary r (fun u => ¬ ∃ v, Value r F u v) := by
    intro Γ instScope u hu
    apply TypedPure.neg
    apply TypedPure.ex
    exact valueFormula r F (.wk hu) .top
  apply Classical.byContradiction
  intro no
  obtain ⟨a,n,prev⟩ := nameMinimum (Q := fun u => ¬ ∃ v, Value r F u v) B.rows B.sep B.foundation dp ⟨x,no⟩
  obtain ⟨f,d,q⟩ := gather B (x := a) (F := F)
    (fun u p e => Classical.byContradiction (prev u p e))
  exact n (appendValue B d q)

#print axioms existsValue
end LTF.CHOICE.Collapse.Valuation
