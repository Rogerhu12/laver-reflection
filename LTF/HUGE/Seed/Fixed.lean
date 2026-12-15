import LTF.HUGE.Seed.Cardinality

/-! The fixed-point argument takes place in the internal omega. Induction applies to the definable graph, including at nonstandard indices. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

namespace Shift
variable (S : Shift r V W e)
include S

theorem fixedEmpty (d : EmptyAt r x) : Reads r e x x := by
  obtain ⟨y,h⟩ := S.total (S.src.bound.empty x d)
  have k := (S.empty h).mp d
  have u := S.src.sets.extensionality (a := y) (b := x)
    (fun z => iff_of_false (k z) (d z))
  exact u ▸ h

theorem fixedNext (d : Reads r e x x) (s : Next r x y) : Reads r e y y := by
  obtain ⟨z,h⟩ := S.total (S.src.next (S.dom d) s)
  have k := (S.next d h).mp s
  have q := S.src.sets.successor_unique k s
  exact q ▸ h

theorem fixedNat (d : InOmega r n) : Reads r e n n := by
  have Z := S.src.sets
  obtain ⟨t,g⟩ := (Z.ground n).infinity
  exact Arithmetic.natInduct (Z.base n) g (Q := fun x => Reads r e x x)
    (.reads (.param e) .root .root) (fun _ => S.fixedEmpty)
    (fun _ _ fix _ => S.fixedNext fix) ((Z.natural n).mpr d)

theorem fixedOmega (m : r w V) (num : ∀ i, r i w ↔ InOmega r i) : Reads r e w w := by
  have Z := S.src.sets
  have B := Z.base w
  have lim := Z.omegaLimit num
  have small : ∀ i, r i w → ¬ Limit r i := by
    intro i l q
    obtain ⟨t,g⟩ := (Z.ground i).infinity
    rcases Arithmetic.peel B g ((Z.natural i).mpr ((num i).mp l)) with no|⟨a,k,s⟩
    · exact q.2.1 no
    obtain ⟨j,mj,u⟩ := q.2.2 a k
    rcases (s j).mp mj with f|rfl
    · exact B.asymm f u
    exact B.ir _ u
  obtain ⟨y,h⟩ := S.total m
  have ly := (S.limit h).mp lim
  have f : Parallel (Ctx.nil S) (fun _ => ∀ i, r i w → ¬ Limit r i)
      (fun _ => ∀ i, r i y → ¬ Limit r i) := by
    apply Parallel.onSet (.param h)
    exact .neg (.limit .top)
  rcases B.compareOrd lim.1 ly.1 with eq|lt|gt
  · subst y
    exact h
  · exact (f.closed.mp small w lt lim).elim
  exact (small y gt ly).elim

#print axioms fixedOmega
#print axioms fixedNat
end Shift

end LTF.HUGE.Standard.Seed
