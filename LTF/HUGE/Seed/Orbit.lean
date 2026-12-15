import LTF.HUGE.Seed.Critical
import LTF.HUGE.Seed.Definitions

/-! Induct on the internal index. The graph stays fixed throughout the induction, and the invariant refers to every previous value of the same graph. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D o : X}
variable {B : X} {a' b' c' : X}
structure Orbit (E : Shift r V W e) (w l n D K o k : X) : Prop where
  nat : InOmega r n
  num : ∀ i, r i w ↔ InOmega r i
  limit : Limit r l
  level : RankStage r l V
  above : r w l
  dom : Next r n D
  seq : MapsTo r K D l
  zero : EmptyAt r o
  start : Reads r K o k
  first : First r e k
  step : ∀ i, r i n → ∃ j x y, Next r i j ∧ Reads r K i x ∧ Reads r K j y ∧ Reads r e x y

def SoundAt (r : X → X → Prop) (e w K i : X) :=
  ∀ x, Reads r K i x → CardinalAbove r w x ∧ (∀ y, Reads r e x y → r x y) ∧
    ∀ j, r j i → ∀ y, Reads r K j y → r y x

theorem soundDef : TypedPure r id (SoundAt r e w K) := by
  unfold SoundAt
  apply TypedPure.all
  apply TypedPure.imp (.reads (.param K) (.wk .root) .top)
  apply TypedPure.both (Define.card w .top)
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.reads (.param e) (.wk .top) .top) (.mem (.wk .top) .top)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk (.wk .root)))
  apply TypedPure.all
  exact .imp (.reads (.param K) (.wk .top) .top) (.mem .top (.wk (.wk .top)))

namespace Orbit
variable (H : Orbit E w l n D K o k)
include H

theorem omegaLow : r w V :=
  Boundary.ordinal E.src.sets H.limit.1 H.level H.above

theorem low (f : Reads r K i x) : r x V :=
  Boundary.ordinal E.src.sets H.limit.1 H.level (H.seq.2.2 i x f)

theorem atZero (empty : EmptyAt r i) : SoundAt r e w K i := by
  intro x h
  have eq := E.src.sets.extensionality (a := i) (b := o)
    (fun z => iff_of_false (empty z) (H.zero z))
  subst i
  rw [Collapse.single H.seq h H.start]
  exact ⟨H.first.card E (H.low H.start) H.omegaLow H.num,
    fun _ => H.first.grows E,fun j m => (H.zero j m).elim⟩

theorem prev (f : Reads r K j y) (v : Next r i j) : r i n := by
  have ij := (v i).mpr (.inr rfl)
  rcases (H.dom j).mp (Collapse.inDomain H.seq f) with a|rfl
  · exact (E.src.sets.natOrd H.nat).1 _ a i ij
  exact ij

theorem advance (h : SoundAt r e w K i) (v : Next r i j) : SoundAt r e w K j := by
  intro y entry
  obtain ⟨j',x,y',s,a,b,d⟩ := H.step i (H.prev entry v)
  have eq := E.src.sets.successor_unique s v
  subst j'
  have ey := Collapse.single H.seq b entry
  subst y'
  obtain ⟨ca,grow,below⟩ := h x a
  have xy := grow y d
  have cy := (E.card (E.fixedOmega H.omegaLow H.num) d).mp ca
  refine ⟨cy,fun _ u => (E.edge d u).mp xy,?_⟩
  intro t m z f
  rcases (v t).mp m with l|rfl
  · exact cy.1.1 x xy z (below t l z f)
  rw [Collapse.single H.seq f a]
  exact xy

theorem sound (u : InOmega r i) : SoundAt r e w K i := by
  have Z := E.src.sets
  obtain ⟨t,m⟩ := (Z.ground w).infinity
  exact Arithmetic.natInduct (Z.base w) m soundDef (fun _ => H.atZero)
    (fun _ _ h _ => H.advance h) ((Z.natural i).mpr u)

#print axioms sound
end Orbit

end LTF.HUGE.Standard.Seed
