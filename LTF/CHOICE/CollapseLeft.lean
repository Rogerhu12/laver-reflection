import LTF.CHOICE.CollapseFactors
import LTF.CHOICE.CollapseRepresent

/-! Small side of the local jump. Each old ordinal below the
target has a column of its own and hence embeds into the old d. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}

structure SmallSide (r : X → X → Prop) (d δ : X) : Prop where
  limit : Limit r δ
  below : r d δ
  short : BelowDC r d
  collapsed : ∀ b, r b δ → ∃ f, Injects r f b d

theorem initialTrace (I : Initial r s inc) (x : X) (z : Y) :
    s z (inc x) ↔ ∃ a, r a x ∧ inc a = z := by
  constructor
  · intro m
    obtain ⟨a,rfl⟩ := I.down _ _ m
    exact ⟨a,(I.edge a x).mpr m,rfl⟩
  rintro ⟨a,m,rfl⟩
  exact (I.edge a x).mp m

theorem initialClosed (I : Initial r s inc) (x : X) (h : Closed r x) :
    Closed s (inc x) := by
  intro u e v q
  obtain ⟨a,m,rfl⟩ := (initialTrace I _ _).mp e
  obtain ⟨b,n,rfl⟩ := (initialTrace I _ _).mp q
  exact (I.edge _ _).mp (h a m b n)

theorem initialOrdinal (I : Initial r s inc) (x : X) (h : Ordinal r x) :
    Ordinal s (inc x) := by
  refine ⟨initialClosed I x h.1,?_,?_⟩
  · intro z m
    obtain ⟨a,e,rfl⟩ := (initialTrace I _ _).mp m
    exact initialClosed I a (h.2.1 a e)
  intro u v e q
  obtain ⟨a,m,rfl⟩ := (initialTrace I _ _).mp e
  obtain ⟨b,n,rfl⟩ := (initialTrace I _ _).mp q
  exact (h.2.2 a b m n).imp (congrArg inc) (Or.imp (I.edge _ _).mp (I.edge _ _).mp)

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d K L δ : X}

theorem smallSide (h : Presents r d K L P) (reg : Regular r d) (dc : BelowDC r d)
    (lim : Limit r δ) (md : r d δ) (keys : Product r d δ K)
    (allowed : ∀ b, r b δ → ∀ y, r y b → ∀ i k, r i d → OP r i b k → Reads r L k y) :
    SmallSide C.mem (C.check B d) (C.check B δ) := by
  refine ⟨C.checkLimit B δ lim,((C.initial B).edge _ _).mp md,
    (C.collapseStep B h reg dc).2,?_⟩
  intro a ma
  obtain ⟨b,mb,rfl⟩ := (C.checkTrace B δ a).mp ma
  have col := C.collapsedColumn B h reg keys mb (allowed b mb)
  exact col.injects (LTF.CHOICE.Poset.sets C B.toSets) (C.checkOrdinal B d reg.limit.1)

#print axioms smallSide
end LTF.CHOICE.Poset.Context
