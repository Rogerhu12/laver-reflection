import LTF.CHOICE.NaturalAbsolute
import LTF.CHOICE.TapeRank
import LTF.CHOICE.CollapseCofinality

/-! The intersection of the inductive sets is a limit ordinal,
and dependency along every one of its members can be solved. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {w t n : X}
  (B : Base r) (ind : InductiveSet r t)
  (h : ∀ x, r x w ↔ Arithmetic.Natural r x)

include B ind

theorem finiteOrd (e : Arithmetic.Natural r n) : Ordinal r n := by
  refine Arithmetic.natInduct B ind (Q := Ordinal r) (Base.ordinalPure .root) ?_ ?_ e
  · intro z g
    exact ⟨fun _ m => (g _ m).elim,fun _ m => (g _ m).elim,fun _ _ m => (g _ m).elim⟩
  intro a _ k b s
  rw [B.ext b _ (fun x => (s x).trans (B.next a x).symm)]
  exact B.succOrd k

include h

theorem omegaLimit : Limit r w := by
  have ord : Ordinal r w := by
    refine ⟨?_,?_,?_⟩
    · intro a ma b mb
      exact (h b).mpr (Arithmetic.below B ind ((h a).mp ma) mb)
    · intro a ma
      exact Arithmetic.closed B ind ((h a).mp ma)
    intro a b ma mb
    exact B.compareOrd (finiteOrd B ind ((h a).mp ma)) (finiteOrd B ind ((h b).mp mb))
  obtain ⟨z,_,zero⟩ := ind.1
  refine ⟨ord,fun empty => empty z ((h z).mpr (Arithmetic.zero B zero)),?_⟩
  intro i mi
  exact ⟨B.succ i,(h _).mpr (Arithmetic.succ B ((h i).mp mi) (B.next i)),B.step i⟩

theorem omegaDC : BelowDC r w := by
  have ord := (omegaLimit B ind h).1
  intro a ma
  apply Classical.byContradiction
  intro no
  obtain ⟨j,mj,bad,first⟩ := B.toSets.least (P := fun z => ¬ DC r z)
    (.neg (dcPure r)) ord.1 ⟨a,ma,no⟩
  apply bad
  rcases Arithmetic.peel B ind ((h j).mp mj) with e|⟨i,mi,q⟩
  · intro K A _
    refine ⟨j,emptyMap e K,?_⟩
    rintro _ _ ⟨p,m,_⟩
    exact (e p m).elim
  have earlier : BelowDC r j := fun z mz => Classical.byContradiction (first z mz)
  exact earlier.last B.toSets (ord.down mj) mi (fun z => (q z).mp)

#print axioms omegaDC
end LTF.CHOICE.Collapse
