import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseChoice

/-! The set-coded DC principle suffices for every pure rule.
A rule need only be serial on its own legal histories. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {d K f : X}

theorem Sets.sequenceBox (S : Sets r) (c : Closed r d) (K : X) :
    ∃ b, ∀ i, r i d → ∀ t, MapsTo r t i K → r t b := by
  obtain ⟨u,md,mk,cl⟩ := S.rows.common d K
  obtain ⟨q,box⟩ := S.rows.box u
  obtain ⟨b,h⟩ := S.power q
  refine ⟨b,?_⟩
  intro i mi t m
  apply (h t).mpr
  intro p mp
  obtain ⟨j,x,mj,op⟩ := m.1 p mp
  have mx := m.2.2 j x ⟨p,mp,op⟩
  obtain ⟨z,mz,pair⟩ := box j x (cl d md j (c i mi j mj)) (cl K mk x mx)
  exact S.pairEq pair op ▸ mz

theorem DC.pureRule (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (dp : Formula r R) (serial : Serial r d K R) :
    ∃ f, Solution r d K R f := by
  obtain ⟨b,h⟩ := S.sequenceBox ord.1 K
  obtain ⟨A,_,read⟩ := S.pack dp b K
  have ok : Serial r d K (Reads r A) := by
    intro i mi t m
    obtain ⟨x,mx,e⟩ := serial i mi t m
    exact ⟨x,mx,(read t x).mpr ⟨h i mi t m,mx,e⟩⟩
  obtain ⟨f,m,rule⟩ := dc K A ok
  refine ⟨f,m,?_⟩
  intro i x e
  obtain ⟨t,v,q⟩ := rule i x e
  exact ⟨t,v,((read t x).mp q).2.2⟩

def Guard (r : X → X → Prop) (K : X) (R : X → X → Prop) (t x : X) :=
  (∃ y, r y K ∧ R t y) → R t x

theorem guardFormula (dp : Formula r R) (K : X) : Formula r (Guard r K R) := by
  intro Γ instScope t x ht hx
  unfold Guard
  apply TypedPure.imp
  · apply TypedPure.ex
    exact .both (.mem .top (.param K)) (dp (.wk ht) .top)
  exact dp ht hx

def Failure (r R : X → X → Prop) (f i : X) :=
  ∃ x t, Reads r f i x ∧ History r f i t ∧ ¬ R t x

theorem failurePure (dp : Formula r R) (f : X) : TypedPure r id (Failure r R f) := by
  unfold Failure
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk (.wk .root)) (.wk .top))
    (.both (historyPure (.param f) (.wk (.wk .root)) .top) (.neg (dp .top (.wk .top))))

theorem guardSound (S : Sets r) (ord : Ordinal r d) (dp : Formula r R)
    (step : ∀ i, r i d → ∀ t, Solution r i K R t → ∃ x, r x K ∧ R t x)
    (q : Solution r d K (Guard r K R) f) : Solution r d K R f := by
  have ok : ¬ ∃ i, r i d ∧ Failure r R f i := by
    intro bad
    obtain ⟨i,mi,⟨x,t,hit,hist,no⟩,first⟩ := S.least (failurePure dp f) ord.1 bad
    have prior : Solution r i K R t := by
      refine ⟨hist.maps S.rows q.1 ord.1 mi,?_⟩
      intro j y e
      obtain ⟨mj,ey⟩ := (hist.read S.rows).mp e
      obtain ⟨u,h⟩ := S.history f j
      have a : R u y := Classical.byContradiction (fun n => first j mj ⟨y,u,ey,h,n⟩)
      refine ⟨u,h.change ?_,a⟩
      intro k mk z
      exact ⟨fun v => (hist.read S.rows).mpr ⟨ord.2.1 i mi j mj k mk,v⟩,
        fun v => ((hist.read S.rows).mp v).2⟩
    obtain ⟨v,h,g⟩ := q.2 i x hit
    have eq := S.ext v t (fun p => (h p).trans (hist p).symm)
    subst v
    exact no (g (step i mi t prior))
  refine ⟨q.1,?_⟩
  intro i x e
  obtain ⟨t,h⟩ := S.history f i
  exact ⟨t,h,Classical.byContradiction
    (fun n => ok ⟨i,inDomain q.1 e,x,t,e,h,n⟩)⟩

theorem DC.branch (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (dp : Formula r R) (inh : ∃ x, r x K)
    (step : ∀ i, r i d → ∀ t, Solution r i K R t → ∃ x, r x K ∧ R t x) :
    ∃ f, Solution r d K R f := by
  have serial : Serial r d K (Guard r K R) := by
    intro _ _ t _
    by_cases h : ∃ x, r x K ∧ R t x
    · obtain ⟨x,m,e⟩ := h
      exact ⟨x,m,fun _ => e⟩
    obtain ⟨x,m⟩ := inh
    exact ⟨x,m,fun e => (h e).elim⟩
  obtain ⟨f,q⟩ := dc.pureRule S ord (guardFormula dp K) serial
  exact ⟨f,guardSound S ord dp step q⟩

#print axioms DC.branch
end LTF.CHOICE.Collapse
