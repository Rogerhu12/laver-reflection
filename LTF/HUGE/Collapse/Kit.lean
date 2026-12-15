import LTF.HUGE.Collapse.Pure

/-! Ordinary set operations. Choice only applies to an internal set of
nonempty sets. All later applications of choice construct its domain. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

structure Kit (r : X → X → Prop) : Prop where
  B : Base r
  ext : ∀ {a b}, (∀ x, r x a ↔ r x b) → a = b
  empty : ∃ o, EmptyAt r o
  two : ∀ a b, ∃ c, Double r a b c
  union : ∀ a, Row r (fun x => ∃ b, r b a ∧ r x b)
  power : ∀ a, Row r (fun x => Sub r x a)
  minimum : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a
  sep : ∀ {P : X → Prop}, TypedPure r id P → Slice r P
  choice : ∀ a, (∀ x, r x a → ∃ y, r y x) → ∃ f,
    FunctionalOn r (Reads r f) a ∧ ∀ x, r x a → ∀ y, Reads r f x y → r y x

namespace Kit
variable (Z : Kit r)
include Z

theorem cut (a : X) {P : X → Prop} (p : D1 r P) :
    Row r (fun x => r x a ∧ P x) := Z.sep p.one a

theorem least {a : X} {P : X → Prop} (p : D1 r P) (h : ∃ x, r x a ∧ P x) :
    ∃ x, r x a ∧ P x ∧ ∀ y, r y x → r y a → ¬ P y := by
  obtain ⟨A,s⟩ := Z.cut a p
  obtain ⟨u,m,n⟩ := h
  obtain ⟨x,b,c⟩ := Z.minimum A ⟨u,(s u).mpr ⟨m,n⟩⟩
  obtain ⟨am,ax⟩ := (s x).mp b
  exact ⟨x,am,ax,fun y e f g => c y e ((s y).mpr ⟨f,g⟩)⟩

theorem inductionOn {P : X → Prop} (a : X) (p : D1 r P)
    (step : ∀ x, r x a → (∀ y, r y x → r y a → P y) → P x) :
    ∀ x, r x a → P x := by
  intro x hx
  apply Classical.byContradiction
  intro n
  obtain ⟨y,m,w,min⟩ := Z.least (P := fun x => ¬ P x) (fun v => .neg (p v)) ⟨x,hx,n⟩
  exact w (step y m (fun z b c => Classical.byContradiction (min z b c)))

theorem ir (x : X) : ¬ r x x := by
  intro h
  obtain ⟨q,t⟩ := Z.two x x
  obtain ⟨y,m,n⟩ := Z.minimum q ⟨x,(t x).mpr (.inl rfl)⟩
  have e : y = x := Or.elim ((t y).mp m) id id
  subst y
  exact n x h m

theorem emptyEq (p : EmptyAt r a) (q : EmptyAt r b) : a = b :=
  Z.ext (fun x => ⟨fun m => False.elim (p x m),fun m => False.elim (q x m)⟩)

theorem next (a : X) : ∃ b, Next r a b := by
  obtain ⟨c,s⟩ := Z.two a a
  obtain ⟨d,t⟩ := Z.two a c
  obtain ⟨b,u⟩ := Z.union d
  refine ⟨b,fun z => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨v,f,g⟩ := (u z).mp m
    rcases (t v).mp f with rfl|rfl
    · exact .inl g
    exact .inr (Or.elim ((s z).mp g) id id)
  · rintro (m|e)
    · exact (u z).mpr ⟨a,(t a).mpr (.inl rfl),m⟩
    exact (u z).mpr ⟨c,(t c).mpr (.inr rfl),(s z).mpr (.inl e)⟩

theorem nextEq (p : Next r a b) (q : Next r a c) : b = c :=
  Z.ext (fun x => (p x).trans (q x).symm)

theorem join (a b : X) : Row r (fun x => r x a ∨ r x b) := by
  obtain ⟨c,s⟩ := Z.two a b
  obtain ⟨d,t⟩ := Z.union c
  refine ⟨d,fun x => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨v,m,n⟩ := (t x).mp h
    rcases (s v).mp m with rfl|rfl
    · exact .inl n
    exact .inr n
  · rintro (h|h)
    · exact (t x).mpr ⟨a,(s a).mpr (.inl rfl),h⟩
    exact (t x).mpr ⟨b,(s b).mpr (.inr rfl),h⟩

theorem op (x y : X) : ∃ p, OP r x y p := by
  obtain ⟨a,f⟩ := Z.two x x
  obtain ⟨b,g⟩ := Z.two x y
  obtain ⟨c,h⟩ := Z.two a b
  exact ⟨c,a,b,f,g,h⟩

theorem opEq (p : OP r x y a) (q : OP r x y b) : a = b := by
  obtain ⟨c,d,m,n,e⟩ := p
  obtain ⟨u,v,w,g,h⟩ := q
  have i : c = u := Z.ext (fun z => (m z).trans (w z).symm)
  have j : d = v := Z.ext (fun z => (n z).trans (g z).symm)
  subst u v
  exact Z.ext (fun z => (e z).trans (h z).symm)

theorem product (a b : X) :
    Row r (fun p => ∃ x y, r x a ∧ r y b ∧ OP r x y p) := by
  obtain ⟨t,m⟩ := Z.join a b
  obtain ⟨u,n⟩ := Z.power t
  obtain ⟨v,o⟩ := Z.power u
  let P := fun p => ∃ x y, r x a ∧ r y b ∧ OP r x y p
  have dp : D1 r P := by
    intro Γ sc g h
    unfold P
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (par a))
      (.both (.mem .top (par b)) (.op (.wk .top) .top (.wk (.wk h))))
  obtain ⟨q,w⟩ := Z.cut v dp
  refine ⟨q,fun p => ⟨fun h => ((w p).mp h).2,fun h => (w p).mpr ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,f,g,c,d,hc,hd,hp⟩ := h
  have hx := (m x).mpr (.inl f)
  have hy := (m y).mpr (.inr g)
  apply (o p).mpr
  intro z e
  apply (n z).mpr
  intro s j
  rcases (hp z).mp e with rfl|rfl
  · have eq : s = x := Or.elim ((hc s).mp j) id id
    exact eq.symm ▸ hx
  rcases (hd s).mp j with rfl|rfl
  · exact hx
  exact hy

end Kit
#print axioms Kit.inductionOn
#print axioms Kit.product
end LTF.HUGE.Standard.Collapse
