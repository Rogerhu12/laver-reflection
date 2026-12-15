import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseFusion
import LTF.CHOICE.CollapseGround

/-! No new short sequences of old objects, in decision form.
A common strengthening forces the individual values recorded
by a single graph in the ground universe. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {d a p K L : X}
  {P : LTF.CHOICE.Poset r}

theorem Presents.closedThrough (h : Presents r d K L P) (S : Sets r)
    (reg : Regular r d) (low : r a d) : ClosedThrough P a := by
  intro i mi f m desc
  have l : r i d := mi.elim (reg.limit.1.1 a low i) (fun e => e.symm ▸ low)
  have good (j t) (e : Reads r f j t) := (h.carrier t).mp (m.2.2 j t e)
  have ok : Together r f := by
    intro j k t u e q x y z a b
    let tj : P.Cond := ⟨t,m.2.2 j t e⟩
    let uk : P.Cond := ⟨u,m.2.2 k u q⟩
    rcases (reg.limit.1.down l).2.2 j k (inDomain m e) (inDomain m q) with eq|jk|kj
    · subst k
      rw [LTF.CHOICE.Collapse.single m q e] at b
      exact (good j t e).one x y z a b
    · obtain ⟨w,mw,pair⟩ := a
      exact (good k u q).one x y z
        ⟨w,(h.order uk tj).mp (desc j k t u jk e q) w mw,pair⟩ b
    obtain ⟨w,mw,pair⟩ := b
    exact (good j t e).one x y z a
      ⟨w,(h.order tj uk).mp (desc k j u t kj q e) w mw,pair⟩
  obtain ⟨u,c,_,bound⟩ := closed S reg l m good ok
  have mu := (h.carrier u).mpr c
  refine ⟨u,mu,?_⟩
  intro j t e
  exact (h.order ⟨u,mu⟩ ⟨t,m.2.2 j t e⟩).mpr (bound j t e)

def AtIndex (r : X → X → Prop) (d B : X) (R : X → X → Prop) (t q : X) :=
  ∃ i, r i d ∧ MapsTo r t i B ∧ R i q

theorem indexFormula (d B : X) (dp : Formula r R) :
    Formula r (AtIndex r d B R) := by
  intro Γ instScope t q ht hq
  unfold AtIndex
  apply TypedPure.ex
  exact .both (.mem .top (.param d)) (.both (mapsPure (.wk ht) .top (.param B))
    (dp .top (.wk hq)))

theorem DC.meet (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (mp : r p P.base) (dp : Formula r R)
    (dense : ∀ i, r i d → ∀ x, r x P.base → Reads r P.graph x p →
      ∃ y, r y P.base ∧ Reads r P.graph y x ∧ R i y) :
    ∃ x, r x P.base ∧ Reads r P.graph x p ∧
      ∀ i, r i d → ∃ y, r y P.base ∧ Reads r P.graph x y ∧ R i y := by
  obtain ⟨f,x,run,mx,xp,lower⟩ :=
    dc.fuse S ord cl mp (indexFormula d P.base dp) (by
      intro i mi t path u mu up _
      obtain ⟨y,my,l,e⟩ := dense i mi u mu up
      exact ⟨y,my,l,i,mi,path.1,e⟩)
  refine ⟨x,mx,xp,?_⟩
  intro i mi
  obtain ⟨y,e,_⟩ := run.1.2.1 i mi
  obtain ⟨t,h,_,_,j,_,m,q⟩ := run.2 i y e
  have a := h.maps S.rows run.1 ord.1 mi
  have eq : j = i := by
    apply S.ext
    intro k
    constructor
    · intro l
      obtain ⟨_,s,_⟩ := m.2.1 k l
      exact inDomain a s
    intro l
    obtain ⟨_,s,_⟩ := a.2.1 k l
    exact inDomain m s
  exact ⟨y,run.1.2.2 i y e,lower i y e,eq ▸ q⟩

def Relation (r : X → X → Prop) (D : X → X → X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {i q y : Γ → X}, SlotVar id i → SlotVar id q → SlotVar id y →
    TypedPure r id (fun z => D (i z) (q z) (y z))

theorem DC.decide (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (mp : r p P.base)
    {D : X → X → X → Prop} (dp : Relation r D)
    (dense : ∀ i, r i d → ∀ x, r x P.base → Reads r P.graph x p →
      ∃ y, r y P.base ∧ Reads r P.graph y x ∧ ∃ z, r z K ∧ D i y z)
    (mono : ∀ i, r i d → ∀ x y, r x P.base → r y P.base → Reads r P.graph x y →
      ∀ z, D i y z → D i x z)
    (one : ∀ i, r i d → ∀ x, r x P.base → ∀ y z, D i x y → D i x z → y = z) :
    ∃ x f, r x P.base ∧ Reads r P.graph x p ∧ MapsTo r f d K ∧
      ∀ i z, Reads r f i z → D i x z := by
  have dr : Formula r (fun i y => ∃ z, r z K ∧ D i y z) := by
    intro Γ instScope i y hi hy
    apply TypedPure.ex
    exact .both (.mem .top (.param K)) (dp (.wk hi) (.wk hy) .top)
  obtain ⟨x,mx,xp,h⟩ := dc.meet S ord cl mp dr dense
  have read : Formula r (fun i z => D i x z) := by
    intro Γ instScope i z hi hz
    exact dp hi (.param x) hz
  have total : ∀ i, r i d → ∃ z, r z K ∧ D i x z := by
    intro i mi
    obtain ⟨y,my,l,z,mz,e⟩ := h i mi
    exact ⟨z,mz,mono i mi x y mx my l z e⟩
  obtain ⟨f,m,e⟩ := S.collect read total
    (fun i mi y z _ _ => one i mi x mx y z)
  exact ⟨x,f,mx,xp,m,fun i z q => ((e i z).mp q).2.2⟩

#print axioms Presents.closedThrough
#print axioms DC.decide
end LTF.CHOICE.Collapse
