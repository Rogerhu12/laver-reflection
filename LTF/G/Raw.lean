import LTF.G.Rows
namespace LTF.G
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
  {i : α → β}

def Encloses (r : α → α → Prop) (x : α) := ∃ t, r x t ∧ Closed r t
def PairBound (r : α → α → Prop) (t : α) :=
  ∃ b, ∀ x y, r x t → r y t → ∃ p, r p b ∧ OP r x y p

/-- Fixed instances of inclusion elementarity before passing to the quotient. -/
structure Raw (r : α → α → Prop) (s : β → β → Prop) (i : α → β) : Prop where
  below : ∀ x v, s v (i x) → ∃ u, i u = v
  unit : Row s (fun v => ∃ x, i x = v)
  pairCut : ∀ x y, Slice s (fun z => z = i x ∨ z = i y)
  joinCut : ∀ x y, Slice s (fun z => s z (i x) ∨ s z (i y))
  two : ∀ x y, (∃ p, Double r x y p) ↔ ∃ p, Double s (i x) (i y) p
  join : ∀ x y, Row r (fun z => r z x ∨ r z y) ↔ Row s (fun z => s z (i x) ∨ s z (i y))
  cover : ∀ x, Encloses r x ↔ Encloses s (i x)
  op : ∀ x y p, OP r x y p ↔ OP s (i x) (i y) (i p)
  box : ∀ x, PairBound r x ↔ PairBound s (i x)

namespace Raw
variable (T : Raw r s i)
include T

theorem twoBelow (x y : α) : ∃ p, Double r x y p := by
  obtain ⟨u,hu⟩ := T.unit
  obtain ⟨p,hp⟩ := T.pairCut x y u
  apply (T.two x y).mpr
  refine ⟨p,fun z => (hp z).trans ⟨And.right,fun d => ⟨?_,d⟩⟩⟩
  apply (hu z).mpr
  exact d.elim (fun e => ⟨x,e.symm⟩) (fun e => ⟨y,e.symm⟩)

theorem rows : Rows r := by
  obtain ⟨u,hu⟩ := T.unit
  refine ⟨T.twoBelow,?_,?_,?_⟩
  · intro x y
    obtain ⟨p,hp⟩ := T.joinCut x y u
    apply (T.join x y).mpr
    refine ⟨p,fun z => (hp z).trans ⟨And.right,fun d => ⟨?_,d⟩⟩⟩
    exact (hu z).mpr (d.elim (T.below x z) (T.below y z))
  · intro x
    apply (T.cover x).mpr
    refine ⟨u,(hu _).mpr ⟨x,rfl⟩,?_⟩
    intro z e v d
    obtain ⟨a,rfl⟩ := (hu z).mp e
    exact (hu v).mpr (T.below a v d)
  · intro x
    apply (T.box x).mpr
    refine ⟨u,?_⟩
    intro z w e d
    obtain ⟨a,rfl⟩ := T.below x z e
    obtain ⟨b,rfl⟩ := T.below x w d
    obtain ⟨v,hv⟩ := T.twoBelow a a
    obtain ⟨t,ht⟩ := T.twoBelow a b
    obtain ⟨p,hp⟩ := T.twoBelow v t
    exact ⟨i p,(hu _).mpr ⟨p,rfl⟩,(T.op a b p).mp ⟨v,t,hv,ht,hp⟩⟩

end Raw

theorem Rows.rawUnion (T : Rows r) (x : α) (cut : Slice r (fun u => ∃ v, r v x ∧ r u v)) :
    Row r (fun u => ∃ v, r v x ∧ r u v) := by
  obtain ⟨t,xt,cl⟩ := T.cover x
  obtain ⟨z,hz⟩ := cut t
  refine ⟨z,fun u => (hz u).trans ⟨And.right,fun d => ⟨?_,d⟩⟩⟩
  obtain ⟨v,vx,uv⟩ := d
  exact cl v (cl x xt v vx) u uv

#check Raw.rows
#print axioms Raw.rows
#print axioms Rows.rawUnion
end LTF.G
