import LTF.HUGE.Set.Interpret

/-! Pair membership, function domains, and the range of the
literal graph. The direction of the uniqueness equality is reversed
once, at the boundary with the G library. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem empty (h : Slot i s a x) : View r i s (emptyZ a) (G.EmptyAt r x) := by
  unfold emptyZ G.EmptyAt
  apply View.all
  intro t
  exact (mem .top h.wk).neg

theorem next (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (succZ a b) (G.Next r x y) := by
  unfold succZ G.Next
  apply View.all
  intro t
  exact (mem .top k.wk).iff ((mem .top h.wk).either (eq .top h.wk))

theorem double (m : Slot i s c z) (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (pairZ c a b) (G.Double r x y z) := by
  unfold pairZ G.Double
  apply View.all
  intro t
  exact (mem .top m.wk).iff ((eq .top h.wk).either (eq .top k.wk))

theorem op (m : Slot i s c z) (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (ordered c a b) (G.OP r x y z) := by
  unfold ordered ex₂ G.OP
  apply View.ex
  intro l
  apply View.ex
  intro t
  exact .both (double Slot.top.wk h.wk.wk h.wk.wk)
    (.both (double .top h.wk.wk k.wk.wk) (double m.wk.wk Slot.top.wk .top))

theorem entry (m : Slot i s c z) (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (atZ c a b) (G.Reads r z x y) := by
  unfold atZ inSet G.Reads
  apply View.ex
  intro l
  exact .both (mem .top m.wk) (op .top h.wk k.wk)

theorem sub (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (subSet a b) (G.Sub r x y) := by
  unfold subSet onSet G.Sub
  apply View.all
  intro t
  exact (mem .top h.wk).imp (mem .top k.wk)

def RawGraph (r : X → X → Prop) (f d : X) :=
  (∀ p, r p f → ∃ x, r x d ∧ ∃ y, G.OP r x y p) ∧
  (∀ x, r x d → ∃ y, G.Reads r f x y ∧ ∀ z, G.Reads r f x z → y = z)

theorem rawGraph (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (functionOn a b) (RawGraph r x y) := by
  unfold functionOn onSet inSet RawGraph
  apply View.both
  · apply View.all
    intro p
    apply View.imp (mem .top h.wk)
    apply View.ex
    intro j
    apply View.both (mem .top k.wk.wk)
    apply View.ex
    intro t
    exact op Slot.top.wk.wk Slot.top.wk .top
  apply View.all
  intro j
  apply View.imp (mem .top k.wk)
  apply View.ex
  intro u
  apply View.both (entry h.wk.wk Slot.top.wk .top)
  apply View.all
  intro t
  exact (entry h.wk.wk.wk Slot.top.wk.wk .top).imp (eq Slot.top.wk .top)

theorem graph (h : Slot i s a x) (k : Slot i s b y) :
    View r i s (functionOn a b) (GraphOn r x y) := by
  apply (rawGraph h k).changeProp
  constructor
  · rintro ⟨m,n⟩
    constructor
    · intro p hp
      obtain ⟨d,l,t,g⟩ := m p hp
      exact ⟨d,t,l,g⟩
    intro d l
    obtain ⟨t,g,u⟩ := n d l
    exact ⟨t,g,fun j v => (u j v).symm⟩
  rintro ⟨m,n⟩
  constructor
  · intro p hp
    obtain ⟨d,t,l,g⟩ := m p hp
    exact ⟨d,l,t,g⟩
  intro d l
  obtain ⟨t,g,u⟩ := n d l
  exact ⟨t,g,fun j v => (u j v).symm⟩

theorem mapsTo (h : Slot i s a x) (k : Slot i s b y) (m : Slot i s c z) :
    View r i s (maps a b c) (G.MapsTo r x y z) := by
  have rng : View r i s (all₂ fun v t => joinZ impS (atZ a v t) (memZ t c))
      (∀ j t, G.Reads r x j t → r t z) := by
    unfold all₂
    apply View.all
    intro j
    apply View.all
    intro t
    exact (entry h.wk.wk Slot.top.wk .top).imp (mem .top m.wk.wk)
  exact ((graph h k).both rng).changeProp and_assoc

#print axioms mapsTo
end View
end LTF.HUGE.Standard.Template
