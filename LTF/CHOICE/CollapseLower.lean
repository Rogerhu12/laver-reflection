import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseHeight

/-! In each proper level of the quotient, one old level of names
suffices for all members. The ordinal bound is chosen in the quotient. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d V F : X} {T J R : C.Universe}

theorem liftBound (h : Levels r d V F) (lim : Limit r d) (tab : C.Table B V T)
    {i b : C.Universe} (mb : C.mem b (C.check B d))
    (uniform : ∀ j, C.mem j i → ∃ a, C.mem a b ∧ Covered C.mem (C.check B F) T J j a)
    (g : Levels C.mem (C.check B d) R J) (small : r P.base V) :
    ∃ c, C.mem c (C.check B d) ∧ Covered C.mem (C.check B F) T J i c := by
  obtain ⟨t,mt,rfl⟩ := (C.checkTrace B _ _).mp mb
  obtain ⟨A,m⟩ := h.total t mt
  obtain ⟨u,U,mu,e,k⟩ := C.lowNames h B.toSets lim mt m small
  refine ⟨C.check B u,((C.initial B).edge _ _).mp mu,?_⟩
  intro x mx
  obtain ⟨j,mj,all⟩ := g.openHeight mx
  obtain ⟨a,ma,p⟩ := uniform j mj
  obtain ⟨v,mv,rfl⟩ := (C.checkTrace B _ _).mp ma
  have low := lim.1.1 t mt v mv
  obtain ⟨W,w⟩ := h.total v low
  apply (C.namedAt B h lim.1 tab (.inl mu) e x).mpr
  apply k
  intro z mz
  obtain ⟨y,my,q⟩ := (C.namedAt B h lim.1 tab (.inl low) w z).mp (p z (all z mz))
  exact ⟨y,h.mono (lim.1.2.1 _ mt) mv w m y my,q⟩

theorem allCovered (h : Levels r d V F) (lim : Limit r d) (tab : C.Table B V T)
    (g : Levels C.mem (C.check B d) R J) (small : r P.base V)
    (reg : Regular C.mem (C.check B d)) :
    ∀ i, C.mem i (C.check B d) →
      ∃ b, C.mem b (C.check B d) ∧ Covered C.mem (C.check B F) T J i b := by
  let D := C.check B d
  let W := C.check B F
  let Q := fun i => ¬ ∃ b, C.mem b D ∧ Covered C.mem W T J i b
  have dp : TypedPure C.mem id Q := by
    unfold Q
    apply TypedPure.neg
    apply TypedPure.ex
    exact .both (.mem .top (.param D)) (coveredDef C.mem W T J (.wk .root) .top)
  have S := (C.base B).toSets
  intro i mi
  apply Classical.byContradiction
  intro no
  obtain ⟨j,mj,bad,first⟩ := S.least dp reg.limit.1.1 ⟨i,mi,no⟩
  have prior : ∀ k, C.mem k j → ∃ b, C.mem b D ∧ Covered C.mem W T J k b :=
    fun k mk => Classical.byContradiction (first k mk)
  obtain ⟨b,mb,u⟩ := (reg.bound j mj).uniform S reg.limit.1 (coveredDef _ W T J) prior
  exact bad (C.liftBound B h lim tab mb u g small)

theorem lowerLevel (h : Levels r d V F) (lim : Limit r d) (tab : C.Table B V T)
    (g : Levels C.mem (C.check B d) R J) (small : r P.base V)
    (reg : Regular C.mem (C.check B d)) {x : C.Universe} (m : C.mem x R) :
    C.Inside V x := by
  obtain ⟨j,Y,mj,q,sub⟩ := (g.rule _ _ g.atEnd _).mp m
  obtain ⟨b,mb,u⟩ := C.allCovered B h lim tab g small reg j mj
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B _ _).mp mb
  obtain ⟨A,dA⟩ := h.total a ma
  obtain ⟨k,K,mk,w,t⟩ := C.lowNames h B.toSets lim ma dA small
  have low (z) (mz : C.mem z x) : C.Inside A z :=
    (C.namedAt B h lim.1 tab (.inl ma) dA _).mp (u z ⟨Y,q,sub z mz⟩)
  obtain ⟨y,my,e⟩ := t x low
  exact ⟨y,h.mono lim.1.1 mk w h.atEnd _ my,e⟩

#print axioms lowerLevel
end LTF.CHOICE.Poset.Context
