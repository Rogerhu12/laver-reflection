import LTF.CHOICE.LiftMap

/-! At a direct cut the support bound of a single condition gives a
shorter restriction that equals the entire condition graph. This uses
the convention that no length tag occurs in a condition. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

structure FullLimit (L : Poset r) (β : X) where
  lower : Sites r β → Poset r
  cut : ∀ i, Projection (lower i).order L.order
  code : Sites r β → X
  stored : ∀ i, Stored (cut i) (code i)
  trim : ∀ (i : Sites r β) (x : L.Cond), Stock.Trim r i.val x.val ((cut i).down x).val
  lowerMem : ∀ i (x : L.Cond), r ((cut i).down x).val L.base
  direct : ∀ x : L.Cond, ∃ i, ((cut i).down x).val = x.val
  single : ∀ (x : L.Cond) i n m, Reads r x.val i n → Reads r x.val i m → n = m

namespace Segment.Frame
variable {D : Policy P} {A : Parameters X} {levels s : X} {L : Poset r}
  {B : Segment D A levels f t L} {N : Network P}
  (F : B.Frame N s)

theorem limitWith (ord : ∀ b, r b D.direct → Ordinal r b) (e : r D.tail D.direct)
    (zero : ∀ (p : P.Cond) z, ¬ r z p.val) : ∃ q : FullLimit L D.tail, q.lower = F.side := by
  have codes (i : Sites r D.tail) := Stock.Family.stores B.sets L.base i.val
  let c := fun i : Sites r D.tail => Classical.choose (codes i)
  refine ⟨⟨F.side,fun i => (F.initial ord).upper i L.graph F.orderRead,c,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i x y
    have h := Classical.choose_spec (codes i)
    apply (h x.val y x.property).trans
    refine ⟨fun k => (F.toFamily.trimmed i x).unique B.sets k,?_⟩
    intro l
    rw [← l]
    exact F.toFamily.trimmed i x
  · exact F.toFamily.trimmed
  · exact fun i x => (F.toFamily.carrier _).mpr ((F.initial ord).full i (F.toFamily.cut i x))
  · intro x
    obtain ⟨a,m,w⟩ := (B.good x).2.1 D.tail e
    let i : Sites r D.tail := ⟨a,m⟩
    have h : Stock.Trim r a x.val x.val := by
      intro z
      refine ⟨fun k => ⟨k,?_⟩,And.left⟩
      rcases (B.extra x).2.1 z k with b|⟨j,n,l,o⟩
      · exact (zero (B.head x) z b).elim
      exact ⟨j,n,w j l l n ⟨z,k,o⟩,o⟩
    exact ⟨i,(F.toFamily.trimmed i x).unique B.sets h⟩
  intro x i n m k l
  obtain ⟨z,u,g⟩ := k
  rcases (B.extra x).2.1 z u with h|⟨j,v,b,o⟩
  · exact (zero (B.head x) z h).elim
  have h : r i D.tail := by rwa [(op_unique g o).1]
  exact (B.extra x).2.2 i h n m ⟨z,u,g⟩ l

include F in
theorem limit (ord : ∀ b, r b D.direct → Ordinal r b) (e : r D.tail D.direct)
    (zero : ∀ (p : P.Cond) z, ¬ r z p.val) : Nonempty (FullLimit L D.tail) := by
  obtain ⟨q,_⟩ := F.limitWith ord e zero
  exact ⟨q⟩

end Segment.Frame
#print axioms Segment.Frame.limit
end LTF.CHOICE.Lift.Iteration
