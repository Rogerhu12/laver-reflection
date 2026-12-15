import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseUnion
import LTF.CHOICE.CollapseChoice

/-! On a well-ordered key set the bounded-inverse-image test is
equivalent to an internal enumeration by an ordinal below d. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L W t f a : X}

def Enumerated (r : X → X → Prop) (d K t : X) :=
  ∃ a f, r a d ∧ MapsTo r f a K ∧ ∀ x, Located r t x ↔ ∃ i, Reads r f i x

def Coincide (r : X → X → Prop) (f h i j : X) :=
  ∃ x, Reads r f i x ∧ Reads r h j x

theorem coincideFormula (r : X → X → Prop) (f h : X) : Formula r (Coincide r f h) := by
  intro Γ instScope i j hi hj
  unfold Coincide
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk hi) .top) (TypedPure.reads (.param h) (.wk hj) .top)

theorem Enumerated.small (e : Enumerated r d K t) (S : Sets r) (reg : Regular r d) :
    Small r d K t := by
  obtain ⟨a,f,ma,m,domain⟩ := e
  intro h inj
  have eachBound : ∀ i, r i a → ∃ b, r b d ∧ Bounds r (Coincide r f h) i b := by
    intro i _
    by_cases hit : ∃ j, Coincide r f h i j
    · obtain ⟨j,x,fx,hx⟩ := hit
      obtain ⟨b,hb,l⟩ := reg.limit.2.2 j (inDomain inj.1 hx)
      refine ⟨b,hb,?_⟩
      rintro k ⟨y,fy,hy⟩
      rw [single m fy fx] at hy
      exact inj.2 j k x hx hy ▸ l
    exact ⟨a,ma,fun j p => (hit ⟨j,p⟩).elim⟩
  obtain ⟨b,hb,u⟩ := (reg.bound a ma).sections S reg.limit.1
    (coincideFormula r f h) eachBound
  refine ⟨b,hb,?_⟩
  intro j x e g
  obtain ⟨i,q⟩ := (domain x).mp g
  exact u i (inDomain m q) j ⟨x,q,e⟩

def Unused (r : X → X → Prop) (t f x : X) :=
  Located r t x ∧ ¬ ∃ i, Reads r f i x

theorem unusedFormula (r : X → X → Prop) (t : X) : Formula r (Unused r t) := by
  intro Γ instScope f x hf hx
  unfold Unused Located
  apply TypedPure.both
  · apply TypedPure.ex
    exact TypedPure.reads (.param t) (.wk hx) .top
  apply TypedPure.neg
  apply TypedPure.ex
  exact TypedPure.reads (.wk hf) .top (.wk hx)

theorem unusedInjects (rows : Rows r) (ord : Ordinal r a) (m : MapsTo r f a K)
    (run : Follows r (Select r K W (Unused r t)) f) : Injects r f a K := by
  refine ⟨m,?_⟩
  have apart (i j x) (ei : Reads r f i x) (ej : Reads r f j x) (l : r i j) : False := by
    obtain ⟨v,p,w⟩ := run j x ej
    exact w.2.1.2 ⟨i,(p.read rows).mpr ⟨l,ei⟩⟩
  intro i j x ei ej
  rcases ord.2.2 i j (inDomain m ei) (inDomain m ej) with eq|l|l
  · exact eq
  · exact (apart i j x ei ej l).elim
  exact (apart j i x ej ei l).elim

theorem Small.enumerated (s : Small r d K t) (S : Sets r) (ord : Ordinal r d)
    (o : WellOrdered r K W) (typed : ∀ x, Located r t x → r x K) :
    Enumerated r d K t := by
  have dp : Formula r (Unused r t) := unusedFormula r t
  obtain ⟨f,run,m|⟨a,ma,m,stop⟩⟩ :=
    S.recursion ord (selectFormula dp K W) (o.det (Unused r t)) K
  · obtain ⟨b,hb,l⟩ := s f (unusedInjects S.rows ord m run)
    obtain ⟨x,e,_⟩ := m.2.1 b hb
    obtain ⟨_,_,v⟩ := run b x e
    exact (S.irrefl b (l b x e v.2.1.1)).elim
  refine ⟨a,f,ma,m,?_⟩
  intro x
  constructor
  · intro h
    apply Classical.byContradiction
    intro miss
    obtain ⟨y,my,k⟩ := o.pick S dp (t := f) ⟨x,typed x h,h,miss⟩
    exact stop y my k
  rintro ⟨i,e⟩
  obtain ⟨_,_,v⟩ := run i x e
  exact v.2.1.1

theorem Condition.key (h : Condition r d K L t) (x) (m : Located r t x) : r x K := by
  obtain ⟨y,p,hp,op⟩ := m
  obtain ⟨i,j,hi,_,pair⟩ := h.typed p hp
  exact (op_unique op pair).1.symm ▸ hi

theorem domainCriterion (S : Sets r) (reg : Regular r d) (o : WellOrdered r K W)
    (typed : ∀ x, Located r t x → r x K) :
    Small r d K t ↔ Enumerated r d K t :=
  ⟨fun h => h.enumerated S reg.limit.1 o typed,fun h => h.small S reg⟩

#print axioms domainCriterion
end LTF.CHOICE.Collapse
