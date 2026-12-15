import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseUnion

/-! A partial enumeration suffices. Empty fibers need no chosen
default. Bounds on the fibers are obtained by regularity inside the
extension model. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {E : X → Prop} {d K L h : X}

def Short (r : X → X → Prop) (d : X) (E : X → Prop) :=
  ∃ a f, r a d ∧ (∀ x, E x ↔ ∃ i, r i a ∧ Reads r f i x) ∧
    ∀ i, r i a → ∀ x y, Reads r f i x → Reads r f i y → x = y

def IsUnion (r : X → X → Prop) (E : X → Prop) (u : X) :=
  ∀ z, r z u ↔ ∃ t, E t ∧ r z t

theorem IsUnion.read (e : IsUnion r E u) (x y : X) :
    Reads r u x y ↔ ∃ t, E t ∧ Reads r t x y := by
  constructor
  · rintro ⟨p,h,m⟩
    obtain ⟨t,g,l⟩ := (e p).mp h
    exact ⟨t,g,p,l,m⟩
  rintro ⟨t,g,p,l,m⟩
  exact ⟨p,(e p).mpr ⟨t,g,l⟩,m⟩

theorem Short.small (s : Sets r) (reg : Regular r d)
    (e : IsUnion r E u) (a : Short r d E)
    (pieces : ∀ t, E t → Small r d K t) : Small r d K u := by
  obtain ⟨cap,f,low,read,one⟩ := a
  intro h inj
  have localBound (i : X) (hi : r i cap) :
      ∃ b, r b d ∧ Bounds r (InSection r f h) i b := by
    by_cases has : ∃ t, Reads r f i t
    · obtain ⟨t,l⟩ := has
      obtain ⟨b,hb,g⟩ := pieces t ((read t).mpr ⟨i,hi,l⟩) h inj
      refine ⟨b,hb,?_⟩
      rintro j ⟨v,x,y,mv,mx,my⟩
      rw [one i hi v t mv l] at my
      exact g j x mx ⟨y,my⟩
    refine ⟨cap,low,?_⟩
    rintro j ⟨t,_,_,m,_⟩
    exact (has ⟨t,m⟩).elim
  obtain ⟨b,hb,g⟩ := (reg.bound cap low).sections s reg.limit.1
    (sectionFormula r f h) localBound
  refine ⟨b,hb,?_⟩
  rintro j x mx ⟨y,k⟩
  obtain ⟨t,m,n⟩ := (e.read x y).mp k
  obtain ⟨i,hi,l⟩ := (read t).mp m
  exact g i hi j ⟨t,x,y,l,mx,n⟩

theorem Short.legal (s : Sets r) (reg : Regular r d)
    (e : IsUnion r E u) (a : Short r d E)
    (pieces : ∀ t, E t → Condition r d K L t)
    (compat : ∀ t v, E t → E v → Compatible r t v) : Condition r d K L u where
  typed := by
    intro p hp
    obtain ⟨t,b,m⟩ := (e p).mp hp
    exact (pieces t b).typed p m
  one := by
    intro x y z h k
    obtain ⟨t,b,m⟩ := (e.read x y).mp h
    obtain ⟨v,c,n⟩ := (e.read x z).mp k
    exact compat _ _ b c x y z m n
  small := a.small s reg e (fun t h => (pieces t h).small)

/-- A projected condition determines at most one coordinate value.
An internal injection of the prefix carrier into a short ordinal
therefore bounds the whole family. -/
theorem shortOfPrefix (s : Sets r) (low : r a d) (inj : Injects r h b a)
    {R : X → X → Prop} (pure : Formula r R)
    (range : ∀ x, E x ↔ r x t ∧ ∃ p, r p b ∧ R p x)
    (single : ∀ p, r p b → ∀ x y, R p x → R p y → x = y) : Short r d E := by
  let F := fun i x => ∃ p, r p b ∧ Reads r h p i ∧ R p x
  have dp : Formula r F := by
    intro Δ instScope i x hi hx
    unfold F
    apply TypedPure.ex
    exact .both (.mem .top (.param b))
      (.both (TypedPure.reads (.param h) .top (.wk hi)) (pure .top (.wk hx)))
  obtain ⟨f,_,m⟩ := s.pack dp a t
  refine ⟨a,f,low,?_,?_⟩
  · intro x
    apply (range x).trans
    constructor
    · rintro ⟨k,p,q,v⟩
      obtain ⟨i,l,_⟩ := inj.1.2.1 p q
      have g := inj.1.2.2 p i l
      exact ⟨i,g,(m i x).mpr ⟨g,k,p,q,l,v⟩⟩
    rintro ⟨i,_,v⟩
    obtain ⟨_,k,p,q,_,w⟩ := (m i x).mp v
    exact ⟨k,p,q,w⟩
  intro i _ x y l k
  obtain ⟨_,_,p,q,e,w⟩ := (m i x).mp l
  obtain ⟨_,_,p',_,e',w'⟩ := (m i y).mp k
  have eq := inj.2 p p' i e e'
  subst p'
  exact single p q x y w w'

#print axioms shortOfPrefix
#print axioms Short.legal
end LTF.CHOICE.Lift
