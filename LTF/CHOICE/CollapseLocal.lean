import LTF.CHOICE.CollapseJump
import LTF.CHOICE.CollapseInverse

/-! The two conclusions needed at a single collapse step.
Only the indicated instances of elementary transfer enter. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {inc move : X → Y} {d δ : X}

/-- The critical ordinal in the two extensions. -/
structure Critical (r : X → X → Prop) (s : Y → Y → Prop)
    (inc move : X → Y) (δ : X) : Prop where
  source : Limit r δ
  target : Ordinal s (inc δ)
  moved : s (inc δ) (move δ)
  old : ∀ i, r i δ → s (inc i) (inc δ)
  content : ∀ a, r a δ → ∀ y, s y (move a) → ∃ i, r i a ∧ inc i = y
  graph : ∀ f i x, r i δ → r x δ → Reads r f i x →
    Reads s (move f) (inc i) (inc x)
  cofinal : ∀ a f, r a δ → Cofinal r f a δ → Cofinal s (move f) (move a) (move δ)

theorem Critical.regular (e : Critical r s inc move δ) (S : Sets s) : Regular r δ := by
  refine ⟨e.source,?_⟩
  intro a ma f m
  apply Classical.byContradiction
  intro no
  have co : Cofinal r f a δ := by
    refine ⟨m,?_⟩
    intro i mi
    apply Classical.byContradiction
    intro miss
    obtain ⟨j,mj,l⟩ := e.source.2.2 i mi
    apply no
    refine ⟨j,mj,?_⟩
    intro k x read
    rcases e.source.1.2.2 x i (m.2.2 k x read) mi with eq|sm|large
    · exact eq.symm ▸ l
    · exact e.source.1.2.1 j mj i l x sm
    exact (miss ⟨k,x,read,large⟩).elim
  have lifted := e.cofinal a f ma co
  obtain ⟨k,y,read,above⟩ := lifted.2 _ e.moved
  obtain ⟨i,mi,rfl⟩ := e.content a ma k (inDomain lifted.1 read)
  obtain ⟨x,q,_⟩ := m.2.1 i mi
  have mx := m.2.2 i x q
  have same := single lifted.1 read (e.graph f i x (e.source.1.1 a ma i mi) mx q)
  rw [same] at above
  exact S.irrefl (inc δ) (e.target.1 _ (e.old x mx) _ above)

/-- A column in the larger extension enumerates each individual
old range. The two set parameters may depend on that range. -/
def Columns (s : Y → Y → Prop) (d K : Y) :=
  ∃ G j, Compatible s G G ∧ ∀ y, s y K → ∃ i, s i d ∧ Appears s G j i y

theorem localJump (S : Sets r) (T : Sets s) (e : Critical r s inc move δ)
    (md : r d δ) (ord : Ordinal s (inc d)) (short : BelowDC r d)
    (collapsed : ∀ b, r b δ → ∃ f, Injects r f b d)
    (columns : ∀ K, Columns s (inc d) (inc K))
    (passage : ∀ K, Passage r s inc move d K)
    (reflect : ∀ K A, (∃ h, Solution s (move d) (move K) (Reads s (move A)) h) →
      ∃ f, Solution r d K (Reads r A) f) :
    Regular r δ ∧ BelowDC r δ := by
  have dc : DC r d := by
    intro K A serial
    obtain ⟨G,j,one,hit⟩ := columns K
    obtain ⟨W,well⟩ := columnOrder T ord one hit
    exact (passage K).jump T (e.source.1.2.1 d md) ord well (reflect K A) serial
  exact ⟨e.regular T,short.raise dc S e.source.1 md collapsed⟩

#print axioms localJump
end LTF.CHOICE.Collapse
