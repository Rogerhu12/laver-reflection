import LTF.CHOICE.Scope
import LTF.CHOICE.LiftOrderGraph

/-! Replacement of a prefix is implemented by keeping the pairs in
the tail, and adjoining exactly the new prefix. No function selecting
a point at each coordinate is used. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

theorem replaceExists (x : Point r a) (p : P.Cond) :
    ∃ y : Point r a, F.head y = p ∧
      ∀ i, r i tail → ∀ n, Reads r y.val i n ↔ Reads r x.val i n := by
  have dp : TypedPure r id (fun z => ∃ i n, r i tail ∧ OP r i n z) := by
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param tail)) (TypedPure.op (.wk .top) .top (.wk (.wk .root)))
  obtain ⟨t,k⟩ := F.sets.sep _ dp x.val
  obtain ⟨y,h,g⟩ := joinReads F.sets.rows p.val t
  have same (i : X) (l : r i tail) (n : X) :
      Reads r y i n ↔ Reads r x.val i n := by
    rw [g,or_iff_right (F.apart p i l n)]
    constructor
    · rintro ⟨z,m,o⟩
      exact ⟨z,((k z).mp m).1,o⟩
    rintro ⟨z,m,o⟩
    exact ⟨z,(k z).mpr ⟨m,i,n,l,o⟩,o⟩
  have e : Ladder.Extra r p.val tail y := by
    refine ⟨fun z l => (h z).mpr (.inl l),?_,?_⟩
    · intro z l
      exact ((h z).mp l).imp id (fun j => ((k z).mp j).2)
    intro i l n m d w
    exact (F.extra x).2.2 _ l _ _ ((same i l n).mp d) ((same i l m).mp w)
  have c := (F.carrier _).mp x.property
  have good : Candidate P tail direct f y := by
    refine ⟨⟨p.val,p.property,e⟩,?_,fun i n m w => c.2.2 i n m ((same i m n).mp w)⟩
    intro b l
    obtain ⟨v,j,u⟩ := c.2.1 b l
    exact ⟨v,j,fun i h m n w => u i h m n ((same i m n).mp w)⟩
  let z : Point r a := ⟨y,(F.carrier _).mpr good⟩
  exact ⟨z,F.unique z p e,same⟩

noncomputable def replace (x : Point r a) (p : P.Cond) : Point r a :=
  Classical.choose (F.replaceExists x p)

theorem replaced (x : Point r a) (p : P.Cond) :
    F.head (F.replace x p) = p ∧
      ∀ i, r i tail → ∀ n, Reads r (F.replace x p).val i n ↔ Reads r x.val i n :=
  Classical.choose_spec (F.replaceExists x p)

theorem stronger {x : Point r a} {p : P.Cond} (h : P.order.le p (F.head x)) :
    F.Le (F.replace x p) x := by
  refine ⟨by rw [(F.replaced x p).1]; exact h,?_⟩
  intro i H C hp n b z m
  exact ⟨n,((F.replaced x p).2 _ i.property n).mpr b,m⟩

theorem greatest {x t : Point r a} {p : P.Cond} (k : F.Le t x)
    (l : P.order.le (F.head t) p) : F.Le t (F.replace x p) := by
  refine ⟨by rw [(F.replaced x p).1]; exact l,?_⟩
  intro i H C hp n b z m
  exact k.2 i C hp n (((F.replaced x p).2 _ i.property n).mp b) z m

end Family
end Stock
#print axioms Stock.Family.replaced
end LTF.CHOICE.Lift
