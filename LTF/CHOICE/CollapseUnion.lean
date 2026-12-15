import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRegular

/-! Local closure for the partial-function collapse.  K is the
set of keys and L is the relation of permitted key/value pairs.
A small domain meets every internal injective d-list of keys on
a bounded set of indices. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L t u f a P : X}

def Located (r : X → X → Prop) (t x : X) := ∃ y, Reads r t x y

def Small (r : X → X → Prop) (d K t : X) :=
  ∀ h, Injects r h d K → ∃ b, r b d ∧
    ∀ i x, Reads r h i x → Located r t x → r i b

def Compatible (r : X → X → Prop) (t u : X) :=
  ∀ x y z, Reads r t x y → Reads r u x z → y = z

structure Condition (r : X → X → Prop) (d K L t : X) : Prop where
  typed : ∀ p, r p t → ∃ x y, r x K ∧ Reads r L x y ∧ OP r x y p
  one : Compatible r t t
  small : Small r d K t

def Together (r : X → X → Prop) (f : X) :=
  ∀ i j t u, Reads r f i t → Reads r f j u → Compatible r t u

def Combined (r : X → X → Prop) (f u : X) :=
  ∀ p, r p u ↔ ∃ i t, Reads r f i t ∧ r p t

theorem Sets.combine (S : Sets r) (m : MapsTo r f a P) : ∃ u, Combined r f u := by
  have dp : TypedPure r id (fun t => ∃ i, Reads r f i t) := by
    apply TypedPure.ex
    exact TypedPure.reads (.param f) .top (.wk .root)
  obtain ⟨q,c⟩ := S.sep _ dp P
  obtain ⟨u,h⟩ := S.union q
  refine ⟨u,?_⟩
  intro p
  apply (h p).trans
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨i,read⟩ := ((c t).mp ht).2
    exact ⟨i,t,read,e⟩
  rintro ⟨i,t,read,e⟩
  exact ⟨t,(c t).mpr ⟨m.2.2 i t read,i,read⟩,e⟩

theorem Combined.atKey (h : Combined r f u) (x y : X) :
    Reads r u x y ↔ ∃ i t, Reads r f i t ∧ Reads r t x y := by
  constructor
  · rintro ⟨p,m,pair⟩
    obtain ⟨i,t,read,e⟩ := (h p).mp m
    exact ⟨i,t,read,p,e,pair⟩
  rintro ⟨i,t,read,p,m,pair⟩
  exact ⟨p,(h p).mpr ⟨i,t,read,m⟩,pair⟩

def InSection (r : X → X → Prop) (f h i j : X) :=
  ∃ t x y, Reads r f i t ∧ Reads r h j x ∧ Reads r t x y

theorem sectionFormula (r : X → X → Prop) (f h : X) :
    Formula r (InSection r f h) := by
  intro Γ instScope i j hi hj
  unfold InSection
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk (.wk (.wk hi))) (.wk (.wk .top)))
    (.both (TypedPure.reads (.param h) (.wk (.wk (.wk hj))) (.wk .top))
      (TypedPure.reads (.wk (.wk .top)) (.wk .top) .top))

theorem Combined.small (e : Combined r f u) (S : Sets r) (reg : Regular r d)
    (low : r a d) (m : MapsTo r f a P)
    (small : ∀ i t, Reads r f i t → Small r d K t) : Small r d K u := by
  intro h inj
  have localBound : ∀ i, r i a → ∃ b, r b d ∧ Bounds r (InSection r f h) i b := by
    intro i hi
    obtain ⟨t,read,uniq⟩ := m.2.1 i hi
    obtain ⟨b,hb,q⟩ := small i t read h inj
    refine ⟨b,hb,?_⟩
    rintro j ⟨v,x,y,mv,mx,my⟩
    rw [uniq v mv] at my
    exact q j x mx ⟨y,my⟩
  obtain ⟨b,hb,q⟩ := (reg.bound a low).sections S reg.limit.1 (sectionFormula r f h) localBound
  refine ⟨b,hb,?_⟩
  rintro j x mx ⟨y,read⟩
  obtain ⟨i,t,mt,my⟩ := (e.atKey x y).mp read
  exact q i (inDomain m mt) j ⟨t,x,y,mt,mx,my⟩

theorem Combined.condition (e : Combined r f u) (S : Sets r) (reg : Regular r d)
    (low : r a d) (m : MapsTo r f a P)
    (typed : ∀ i t, Reads r f i t → Condition r d K L t)
    (ok : Together r f) : Condition r d K L u where
  typed := by
    intro p hp
    obtain ⟨i,t,mt,pt⟩ := (e p).mp hp
    exact (typed i t mt).typed p pt
  one := by
    intro x y z hy hz
    obtain ⟨i,t,mt,p⟩ := (e.atKey x y).mp hy
    obtain ⟨j,v,mv,q⟩ := (e.atKey x z).mp hz
    exact ok i j t v mt mv x y z p q
  small := e.small S reg low m (fun i t mt => (typed i t mt).small)

theorem closed (S : Sets r) (reg : Regular r d) (low : r a d)
    (m : MapsTo r f a P) (typed : ∀ i t, Reads r f i t → Condition r d K L t)
    (ok : Together r f) :
    ∃ u, Condition r d K L u ∧ Combined r f u ∧ ∀ i t, Reads r f i t → ∀ p, r p t → r p u := by
  obtain ⟨u,e⟩ := S.combine m
  exact ⟨u,e.condition S reg low m typed ok,e,fun i t mt p mp => (e p).mpr ⟨i,t,mt,mp⟩⟩

#print axioms closed
end LTF.CHOICE.Collapse
