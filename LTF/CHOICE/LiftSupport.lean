import LTF.CHOICE.Scope
import LTF.CHOICE.LiftNames

/-! The tail support is the ground union over *all* old conditions.
A single regularity calculation at each direct cut bounds this set.
All quantifiers range over elements of the model. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P : Poset r} {image tail domain : X}

def AtImage (r : X → X → Prop) (image p i : X) :=
  ∃ q x, Reads r image p q ∧ Reads r q i x

def Needed (P : Poset r) (image i : X) :=
  ∃ p, r p P.base ∧ AtImage r image p i

def Support (P : Poset r) (image tail domain : X) :=
  ∀ i, r i domain ↔ r i tail ∧ Needed P image i

theorem atImageFormula (r : X → X → Prop) (image : X) :
    Formula r (AtImage r image) := by
  intro Δ instScope p i hp hi
  unfold AtImage
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param image) (.wk (.wk hp)) (.wk .top))
    (TypedPure.reads (.wk .top) (.wk (.wk hi)) .top)

theorem neededPure (P : Poset r) (image : X) : TypedPure r id (Needed P image) := by
  unfold Needed
  apply TypedPure.ex
  exact .both (.mem .top (.param P.base)) (atImageFormula r image .top (.wk .root))

theorem supportExists (P : Poset r) (sep : CutsFor r) (image tail : X) :
    ∃ domain, Support P image tail domain :=
  sep _ (neededPure P image) tail

/-- One of the direct-limit requirements for the combined support.
The regularity input is only over the set of old forcing conditions. -/
theorem Support.bound (s : Sets r) (e : Support P image tail domain)
    (ord : Ordinal r b) (reg : RegularOn r P.base b)
    (small : ∀ p, r p P.base → ∃ v, r v b ∧
      ∀ i, r i b → r i tail → AtImage r image p i → r i v) :
    ∃ v, r v b ∧ ∀ i, r i b → r i domain → r i v := by
  let F := fun p i => r i b ∧ r i tail ∧ AtImage r image p i
  have d : Formula r F := by
    intro Δ instScope p i hp hi
    exact .both (.mem hi (.param b))
      (.both (.mem hi (.param tail)) (atImageFormula r image hp hi))
  have bounds (p : X) (m : r p P.base) : ∃ v, r v b ∧ Bounds r F p v := by
    obtain ⟨v,x,g⟩ := small p m
    exact ⟨v,x,fun i h => g i h.1 h.2.1 h.2.2⟩
  obtain ⟨v,a,h⟩ := reg.sections s ord d bounds
  refine ⟨v,a,?_⟩
  intro i l m
  obtain ⟨u,p,q,t⟩ := (e i).mp m
  exact h p q i ⟨l,u,t⟩

theorem Support.emptyOff (e : Support P image tail domain) (hi : r i tail)
    (off : ¬ r i domain) (hp : r p P.base) (m : Reads r image p c) :
    ¬ Reads r c i a :=
  fun n => off ((e i).mpr ⟨hi,p,hp,c,a,m,n⟩)

/-- Ground splice as the ordinary graph union on disjoint domains.
Keeping the lengths outside the graph makes the empty tail implicit. -/
theorem joinReads (s : Rows r) (b c : X) :
    ∃ f, (∀ z, r z f ↔ r z b ∨ r z c) ∧
    ∀ i v, Reads r f i v ↔ Reads r b i v ∨ Reads r c i v := by
  obtain ⟨f,e⟩ := s.join b c
  refine ⟨f,e,?_⟩
  intro i v
  constructor
  · rintro ⟨z,m,o⟩
    rcases (e z).mp m with g|g
    · exact .inl ⟨z,g,o⟩
    exact .inr ⟨z,g,o⟩
  rintro (⟨z,m,o⟩|⟨z,m,o⟩)
  · exact ⟨z,(e z).mpr (.inl m),o⟩
  exact ⟨z,(e z).mpr (.inr m),o⟩

#print axioms Support.bound
end LTF.CHOICE.Lift
