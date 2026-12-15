import LTF.TOP3.NameInfinity

/-! T3-R. Foundation has a witness at the current front. It is
preserved at every move. For an ordinal this witness is empty.
For a finite bag every new member has an actual preimage. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}

open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (least ordinalHasZero zeroEmpty)
variable [IsPA M] {T : Table s t}

def Minimal (x z : M) := mem z x ∧ ∀ v, mem v z → ¬ mem v x

private theorem leastOrd (p : ∃ i k, bit s (ord i k)) :
    ∃ z, Minimal (bag s) z := by
  obtain ⟨a,b,f⟩ := p
  let P := fun i => ∃ k, bit s (ord i k)
  have dp : Definable P := by
    unfold P bit ord pair S
    definable
  obtain ⟨i,⟨k,g⟩,l⟩ := least dp a ⟨b,f⟩
  have dq : Definable (fun j => bit s (ord i j)) := by
    unfold bit ord pair S
    definable
  obtain ⟨j,r,t⟩ := least dq k g
  refine ⟨ord i j,mem_bag.mpr r,?_⟩
  intro z m n
  obtain ⟨x,y,rfl,e⟩ := mem_ord.mp m
  rcases e with b|⟨rfl,b⟩
  · exact l x b ⟨y,mem_bag.mp n⟩
  · exact t y b (mem_bag.mp n)

private theorem leastBag (a : Depth u u (bag s)) (ne : ∃ v, mem v (bag s)) :
    ∃ z, Depth u u z ∧ Minimal (bag s) z := by
  have b : Bounded u (bag s) := by
    rcases oldOrLarge a with g|⟨_,_,e,_⟩
    · exact g
    · exact (bag_ne_ord e).elim
  by_cases h : ∃ i k, bit s (ord i k)
  · obtain ⟨z,f⟩ := leastOrd h
    exact ⟨z,b z f.1,f⟩
  obtain ⟨v,m⟩ := ne
  have dp : Definable (bit s) := by
    unfold bit pair S
    definable
  obtain ⟨z,g,l⟩ := least dp v (mem_bag.mp m)
  have t := b _ (mem_bag.mpr g)
  refine ⟨z,t,mem_bag.mpr g,?_⟩
  rcases t.view with ⟨i,k,rfl,_⟩|⟨n,r,rfl,_⟩
  · exact (h ⟨i,k,g⟩).elim
  exact fun w e f => l w (child (mem_bag.mp e)) (mem_bag.mp f)

theorem foundation (a : Depth u u x) (ne : ∃ v, mem v x) :
    ∃ z, Depth u u z ∧ Minimal x z := by
  rcases a.view with ⟨i,k,rfl,t,_⟩|⟨_,_,rfl,_⟩
  · obtain ⟨v,m⟩ := ne
    exact ⟨_,betaDepth (lt_of_le_of_lt (zero_le _) t),ordinalHasZero m,
      fun z e => (zeroEmpty z e).elim⟩
  · exact leastBag a ne

private theorem minimalOrd (g : Minimal (ord i k) z) : z = ord (num 0) (num 0) := by
  obtain ⟨a,b,rfl,_⟩ := mem_ord.mp g.1
  have empty : ¬ mem (ord (num 0) (num 0)) (ord a b) :=
    fun m => g.2 _ m (ordinalHasZero g.1)
  rcases zero_le a with p|e
  · exact (empty (H6.Names.comparable.mpr (.inl p))).elim
  rcases zero_le b with p|d
  · exact (empty (H6.Names.comparable.mpr (.inr ⟨e,p⟩))).elim
  rw [← e,← d]

theorem Minimal.moves (g : Minimal x z) (l : lt (num 0) h)
    (a : Ok s u x) (b : Ok s u z) (r : Row T h j) (m : lt (T.action j u) s) :
    Minimal (push s t j x) (push s t j z) := by
  refine ⟨(respects l b a r m).2.mp g.1,?_⟩
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  rcases oldOrLarge a.2 with q|⟨i,k,rfl,_⟩
  · intro v e t
    obtain ⟨w,p,d⟩ := q.inverse f (action l a r m).1 t
    exact g.2 _ ((moveMem f (actOrder T r.small) d (action l b r m).1).mpr e) p
  rw [minimalOrd g,push_eq (ordMove f.base (num 0))]
  exact fun v e => (zeroEmpty v e).elim

#print axioms foundation
#print axioms Minimal.moves
end LTF.TOP3.Command.Names
