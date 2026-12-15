import LTF.HUGE.Collapse.Strong
import LTF.HUGE.Set.Choice

/-! The sequence, its index bounds and its zero are all elements of the
given model. No external length is assigned to this sequence. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

open LTF.B.ArithGraph (InOmega)
variable {n w K D o : X}

theorem kit (Z : ZFC r) (x₀ : X) : Kit r := by
  have H := Z.ground x₀
  exact ⟨Z.base x₀,fun {_ _} => H.ext _ _,H.empty,H.pair,H.union,H.power,H.foundation,
    fun {_} => H.sep _,Z.chooseOn⟩

theorem graphKey (m : GraphOn r f a) (e : Reads r f x y) : r x a := by
  obtain ⟨p,g,h⟩ := e
  obtain ⟨u,v,k,l⟩ := m.1 p g
  obtain ⟨rfl,rfl⟩ := op_unique h l
  exact k

theorem stepMem (s : Next r i j) : r i j := (s i).mpr (.inr rfl)

theorem stepLe (Z : Kit r) (s : Next r i j) (h : Ordinal r a) (l : r i a) : j = a ∨ r j a := by
  have e := Z.nextEq s (Z.B.next i)
  have g : Ordinal r j := e.symm ▸ Z.B.succOrd (h.down l)
  apply Z.B.ordLe g h
  intro x m
  rcases (s x).mp m with p|rfl
  · exact h.1 i l x p
  exact l

theorem cancelNext (Z : Kit r) (s : Next r i j) (t : Next r a j) : i = a := by
  rcases (t i).mp (stepMem s) with m|e
  · rcases (s a).mp (stepMem t) with n|e
    · obtain ⟨p,d⟩ := Z.two i a
      obtain ⟨x,h,q⟩ := Z.minimum p ⟨i,(d i).mpr (.inl rfl)⟩
      rcases (d x).mp h with e|e
      · subst x
        exact False.elim (q a n ((d a).mpr (.inr rfl)))
      subst x
      exact False.elim (q i m ((d i).mpr (.inl rfl)))
    exact e.symm
  exact e

structure Chain (r : X → X → Prop) (n w K k t D o : X) : Prop where
  Z : Kit r
  omega : ∀ i, r i w ↔ InOmega r i
  nat : ∀ i, r i w ↔ Arithmetic.Natural r i
  index : r n w
  nonzero : ¬ EmptyAt r n
  step : Next r n D
  zero : EmptyAt r o
  graph : GraphOn r K D
  first : Reads r K o k
  last : Reads r K n t
  card : ∀ i, r i D → ∃ a, Reads r K i a ∧ CardinalAbove r w a
  inc : ∀ i, r i D → ∀ j, r j D → r i j → ∃ a b, Reads r K i a ∧ Reads r K j b ∧ r a b

namespace Chain
variable (A : Chain r n w K k t D o)
include A

theorem nd : r n D := stepMem A.step

theorem extend (h : r i n) : r i D := (A.step i).mpr (.inl h)

theorem same (h : Reads r K i a) (j : Reads r K i b) : a = b := by
  obtain ⟨_,_,q⟩ := A.graph.2 i (graphKey A.graph h)
  exact (q a h).trans (q b j).symm

theorem info (h : Reads r K i a) : CardinalAbove r w a := by
  obtain ⟨b,m,u⟩ := A.card i (graphKey A.graph h)
  exact A.same m h ▸ u

theorem strict (h : Reads r K i a) (u : Reads r K j b) (l : r i j) : r a b := by
  obtain ⟨c,d,m,n,g⟩ := A.inc i (graphKey A.graph h) j (graphKey A.graph u) l
  have ec := A.same m h
  have ed := A.same n u
  subst c d
  exact g

theorem ordW : Ordinal r w := (A.info A.first).1.down (A.info A.first).2.1

theorem ordN : Ordinal r n := A.ordW.down A.index

theorem ordD : Ordinal r D := by
  have e := A.Z.nextEq (A.Z.B.next n) A.step
  exact e ▸ A.Z.B.succOrd A.ordN

theorem inW (h : r i D) : r i w := by
  rcases (A.step i).mp h with l|rfl
  · exact A.ordW.1 n A.index i l
  exact A.index

theorem ind : InductiveSet r w := by
  refine ⟨⟨o,(A.nat o).mpr (Arithmetic.zero A.Z.B A.zero),A.zero⟩,?_⟩
  intro i h
  obtain ⟨j,s⟩ := A.Z.next i
  exact ⟨j,(A.nat j).mpr (Arithmetic.succ A.Z.B ((A.nat i).mp h) s),s⟩

theorem peel (h : r i D) : i = o ∨ ∃ j, r j i ∧ Next r j i := by
  rcases Arithmetic.peel A.Z.B A.ind ((A.nat i).mp (A.inW h)) with e|e
  · exact .inl (A.Z.emptyEq e A.zero)
  exact .inr e

theorem zeroIndex : r o n := by
  rcases (A.step o).mp (graphKey A.graph A.first) with l|l
  · exact l
  exact False.elim (A.nonzero (l ▸ A.zero))

theorem kt : r k t := A.strict A.first A.last A.zeroIndex

theorem below (h : r i n) (e : Reads r K i a) : r a t := A.strict e A.last h

theorem sub (e : Reads r K i a) : Sub r a t := by
  rcases (A.step i).mp (graphKey A.graph e) with l|l
  · exact (A.info A.last).1.1 a (A.below l e)
  subst i
  have eq := A.same e A.last
  subst a
  exact fun _ h => h

theorem prev (m : r i D) (p : r j i) : r j n := by
  rcases (A.step i).mp m with l|l
  · exact A.ordN.1 i l j p
  exact l ▸ p

theorem nextIndex (p : r i n) (m : Next r i j) : r j D := by
  apply (A.step j).mpr
  exact or_comm.mp (stepLe A.Z m A.ordN p)

theorem nk : r n k := (A.info A.first).1.1 w (A.info A.first).2.1 n A.index

end Chain
#print axioms Chain.peel
#print axioms Chain.nk
end LTF.HUGE.Standard.Collapse
