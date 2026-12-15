import LTF.CHOICE.LiftMasterLadder

/-! Extending a legal graph above a prefix to a larger index set by
empty support. This reuses the direct bounds at all earlier cuts. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

variable (bc : r b.val c.val) (w : Window b u)
  (h : ∀ i, r i v ↔ r i u ∧ r i c.val)
  {p : (F.side b).Cond} {z n x : X}

include bc h in
theorem extent (e : Ladder.Extra r p.val v z) (m : Reads r z x n) : r x c.val := by
  obtain ⟨a,l,o⟩ := m
  rcases e.2.1 a l with k|⟨j,q,k,t⟩
  · have m := ((((F.rest b).self b.property p).read (k := x) (n := n)).mp ⟨a,k,o⟩).1
    exact F.ord.2.1 _ (F.all _ c.property) _ bc _ m
  rw [(op_unique o t).1]
  exact ((h _).mp k).2

include bc h in
theorem expandExtra (e : Ladder.Extra r p.val v z) : Ladder.Extra r p.val u z := by
  refine ⟨e.1,?_,?_⟩
  · intro a l
    rcases e.2.1 a l with k|⟨j,q,k,t⟩
    · exact .inl k
    exact .inr ⟨j,q,((h _).mp k).1,t⟩
  intro i m y n y' n'
  exact e.2.2 i ((h _).mpr ⟨m,F.extent bc h (p := p) e y'⟩) y n y' n'

include limits bc w h in
theorem expandBound (e : Ladder.Extra r p.val v z)
    (bounds : ∀ θ, r θ D.direct ∧ r b.val θ → Ladder.Bounded r v z θ)
    (θ : X) (m : r θ D.direct) : Ladder.Bounded r D.tail z θ := by
  refine F.wholeBound limits w (p := p) (F.expandExtra bc h (p := p) e) ?_ θ m
  intro ρ l
  obtain ⟨d,s,t⟩ := bounds ρ l
  exact ⟨d,s,fun i k j n o => t i k ((h _).mpr ⟨j,F.extent bc h (p := p) e o⟩) n o⟩

include limits bc w h in
theorem acceptHigher (e : Ladder.Extra r p.val v z)
    (bounds : ∀ θ, r θ D.direct ∧ r b.val θ → Ladder.Bounded r v z θ)
    (legal : ∀ i, r i v → ∀ n, Reads r z i n → D.names f i n) :
    ∃ q : (F.side c).Cond, q.val = z ∧ (F.between limits bc).down q = p := by
  have a := F.expandExtra bc h (p := p) e
  have tr := F.trimWindow w (p := p) a
  have good : D.Good c.val f z := by
    refine ⟨⟨_,((F.rest b).head p).property,F.lowerExtra w (p := p) a⟩,
      F.expandBound limits bc w h (p := p) e bounds,?_⟩
    intro i n l k
    have m := F.extent bc h (p := p) e k
    refine ⟨m,?_⟩
    by_cases t : r i b.val
    · exact (((F.rest b).good p).2.2 i n l (tr.read.mpr ⟨t,k⟩)).2
    exact legal i ((h _).mpr ⟨(w _).mpr ⟨l,t⟩,m⟩) n k
  let q : (F.side c).Cond := ⟨z,((F.rest c).last.1 _).mpr good⟩
  exact ⟨q,rfl,Subtype.ext ((F.trimBetween limits bc q).unique B.sets tr)⟩

#print axioms acceptHigher
end LTF.CHOICE.Lift.Iteration.Segment.Frame
