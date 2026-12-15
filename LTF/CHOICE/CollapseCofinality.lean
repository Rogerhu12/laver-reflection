import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSingular

/-! The least failure of internal dependent choice cannot be a
successor, or have cardinality at most an earlier ordinal. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d a b f K A : X}

theorem dcPure (r : X → X → Prop) : TypedPure r id (DC r) := by
  unfold DC Serial
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk (.wk (.wk .root))))
    apply TypedPure.all
    apply TypedPure.imp (mapsPure .top (.wk .top) (.wk (.wk (.wk .top))))
    apply TypedPure.ex
    exact .both (.mem .top (.wk (.wk (.wk (.wk .top)))))
      (TypedPure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
  apply TypedPure.ex
  exact solutionPure (.wk (.wk (.wk .root))) (.wk (.wk .top)) (.wk .top) .top

theorem Solution.path {R : X → X → Prop} (s : Solution r a K R f)
    (ord : Ordinal r d) (ma : r a d) : Path r R d K f := by
  refine ⟨?_,fun i x y u v => single s.1 u v,?_,s.2⟩
  · intro p m
    obtain ⟨i,x,mi,op⟩ := s.1.1 p m
    exact ⟨i,x,ord.1 a ma i mi,s.1.2.2 i x ⟨p,m,op⟩,op⟩
  intro i x e j l
  obtain ⟨y,h,_⟩ := s.1.2.1 j (ord.2.1 a ma i (inDomain s.1 e) j l)
  exact ⟨y,h⟩

theorem BelowDC.last (short : BelowDC r d) (S : Sets r) (ord : Ordinal r d)
    (ma : r a d) (last : ∀ i, r i d → r i a ∨ i = a) : DC r d := by
  intro K A rule
  obtain ⟨f,m⟩ := short a ma K A (fun i mi => rule i (ord.1 a ma i mi))
  obtain ⟨x,mx,h⟩ := rule a ma f m.1
  obtain ⟨g,path,e⟩ := (m.path ord ma).extend S ord ma m.1 mx h
  refine ⟨g,path.maps ?_,path.2.2.2⟩
  intro i
  refine ⟨?_,fun ⟨_,k⟩ => (path.typed k).1⟩
  intro mi
  rcases last i mi with l|rfl
  · exact path.2.2.1 a x e i l
  exact ⟨x,e⟩

theorem Injects.onto (inj : Injects r f d a) (S : Sets r) (ma : r a d) :
    ∃ c, MapsTo r c a d ∧ ∀ x, r x d → ∃ i, Reads r c i x := by
  let R := fun i x => Reads r f x i ∨ x = a ∧ ¬ ∃ z, Reads r f z i
  have dp : Formula r R := by
    intro Γ instScope i x hi hx
    unfold R
    apply TypedPure.either (TypedPure.reads (.param f) hx hi)
    apply TypedPure.both (.eq hx (.param a))
    apply TypedPure.neg
    apply TypedPure.ex
    exact TypedPure.reads (.param f) .top (.wk hi)
  have total : ∀ i, r i a → ∃ x, r x d ∧ R i x := by
    intro i _
    by_cases h : ∃ x, Reads r f x i
    · obtain ⟨x,e⟩ := h
      exact ⟨x,inDomain inj.1 e,.inl e⟩
    exact ⟨a,ma,.inr ⟨rfl,h⟩⟩
  have uniq : ∀ i, r i a → ∀ x y, r x d → r y d → R i x → R i y → x = y := by
    rintro i _ x y _ _ (h|⟨e,n⟩) (q|⟨g,m⟩)
    · exact inj.2 x y i h q
    · exact (m ⟨x,h⟩).elim
    · exact (n ⟨y,q⟩).elim
    exact e.trans g.symm
  obtain ⟨c,mc,read⟩ := S.collect dp total uniq
  refine ⟨c,mc,?_⟩
  intro x mx
  obtain ⟨i,e,_⟩ := inj.1.2.1 x mx
  exact ⟨i,(read i x).mpr ⟨inj.1.2.2 x i e,mx,.inl e⟩⟩

theorem BelowDC.compress (short : BelowDC r d) (S : Sets r) (ord : Ordinal r d)
    (ma : r a d) (inj : Injects r f d a) : DC r d := by
  by_cases max : ∃ i, r i d ∧ ∀ j, r j d → r j i ∨ j = i
  · obtain ⟨i,mi,h⟩ := max
    exact short.last S ord mi h
  obtain ⟨c,m,onto⟩ := inj.onto S ma
  apply short.singular S ord ma (c := c)
  refine ⟨m,?_⟩
  intro i mi
  apply Classical.byContradiction
  intro none
  apply max
  refine ⟨i,mi,?_⟩
  intro j mj
  rcases ord.2.2 j i mj mi with e|l|l
  · exact .inr e
  · exact .inl l
  obtain ⟨k,h⟩ := onto j mj
  exact (none ⟨k,j,h,l⟩).elim

theorem BelowDC.raise (short : BelowDC r a) (atA : DC r a) (S : Sets r)
    (ord : Ordinal r d) (ma : r a d) (lower : ∀ b, r b d → ∃ f, Injects r f b a) :
    BelowDC r d := by
  intro b mb
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,mi,miss,minimal⟩ :=
    S.least (P := fun i => ¬ DC r i) (.neg (dcPure r)) ord.1 ⟨b,mb,fail⟩
  apply miss
  rcases ord.2.2 i a mi ma with e|l|l
  · exact e.symm ▸ atA
  · exact short i l
  obtain ⟨_,inj⟩ := lower i mi
  have earlier : BelowDC r i := fun j mj => Classical.byContradiction (minimal j mj)
  exact earlier.compress S (ord.down mi) l inj

#print axioms BelowDC.raise
end LTF.CHOICE.Collapse
