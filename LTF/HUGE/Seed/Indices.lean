import LTF.HUGE.Seed.Orbit

/-! Read all the cardinal indices, bound the entire sequence by the successor of its last term and place its graph in the source level. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D o : X}
variable {B : X} {a' b' c' : X}
namespace Orbit
variable (H : Orbit E w l n D K o k)
include H

theorem natAt (m : r i D) : InOmega r i := by
  rcases (H.dom i).mp m with d|rfl
  · exact (H.num i).mp ((E.src.sets.omegaLimit H.num).1.1 n ((H.num n).mpr H.nat) i d)
  exact H.nat

theorem indices (last : Reads r K n t) : Indices r n w K k t := by
  refine ⟨D,o,H.dom,H.zero,⟨H.seq.1,H.seq.2.1⟩,H.start,last,?_,?_⟩
  · intro i m
    obtain ⟨x,h,_⟩ := H.seq.2.1 i m
    exact ⟨x,h,(H.sound (H.natAt m) x h).1⟩
  intro i m j l a
  obtain ⟨x,h,_⟩ := H.seq.2.1 i m
  obtain ⟨y,g,_⟩ := H.seq.2.1 j l
  exact ⟨x,y,h,g,(H.sound (H.natAt l) y g).2.2 i a x h⟩

theorem leLast (last : Reads r K n t) (h : Reads r K i x) : r x t ∨ x = t := by
  rcases (H.dom i).mp (Collapse.inDomain H.seq h) with l|rfl
  · exact .inl ((H.sound H.nat t last).2.2 i l x h)
  exact .inr (Collapse.single H.seq h last)

theorem subLast (last : Reads r K n t) (h : Reads r K i x) : G.Sub r x t := by
  rcases H.leLast last h with m|rfl
  · exact (H.sound H.nat t last).1.1.1 x m
  exact fun _ d => d

theorem seqLow (last : Reads r K n t) : r K V := by
  have B := E.src.sets.base n
  have sub : MapsTo r K D (B.succ t) :=
    ⟨H.seq.1,H.seq.2.1,fun i x h => (B.next t x).mpr (H.leLast last h)⟩
  have dn := E.src.next (E.dom (E.fixedNat H.nat)) H.dom
  exact E.src.graph dn (E.src.next (H.low last) (B.next t)) sub

#print axioms indices
#print axioms seqLow
end Orbit

end LTF.HUGE.Standard.Seed
