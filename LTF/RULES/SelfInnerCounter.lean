import LTF.RULES.SelfInnerCanonical

/-! Negative universals have a counterexample at an actual assignment
update. The update need not be the least spelling: a self-law can
force the body false at the original assignment. The positive
universal interface deliberately accepts every such update. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s e i y : M}

private theorem bodyFalse
    (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (closed : SelfClosed p s e (S (atom 4 i y)))
    (unmarked : ¬ mark s (atom 4 i y) e)
    (forced : Forces p s (atom 4 i y) e False) :
    Forces p s y e False := by
  intro t bodyTable
  apply iff_of_false _ id
  intro yes
  have prefixClosed : SelfClosed p s e (atom 4 i y) :=
    fun j a small => closed j a (lt_trans small (lt_succ_self _))
  obtain ⟨z,prefixTable,kept⟩ := extendWith live prefixClosed
    (fun _ _ pos neg => live.separate admitted pos neg) bodyTable
  have atBody : bit z y := (kept y (lt_succ_self y)).mp yes
  have legal : Free.Legal p s (atom 4 i y) e z True :=
    Free.leafLegal ⟨i,y,.inr (.inr rfl)⟩ (fun _ => trivial)
      (fun hit => (unmarked hit).elim)
  obtain ⟨u,full,old,top⟩ := Free.advance prefixTable.1 legal
  have lowerLaw : SelfExtension.Law (atom 4 i y) u := by
    intro j a small yes
    exact (old _ (lt_trans (Choice.rightSmall 4 j a) small)).mp
      (prefixTable.2 j a small ((old _ small).mpr yes))
  have law : SelfExtension.Law (S (atom 4 i y)) u := by
    intro j a small yes
    rcases lt_succ.mp small with low | eq
    · exact lowerLaw j a low yes
    · have bodyEq : a = y := (pair_inj (pair_inj (pair_inj eq).2).2).1
      subst a
      exact (old y (Choice.rightSmall 4 i y)).mp atBody
  exact (forced u ⟨full,law⟩).mp (top.mpr trivial)

theorem counterChange (admitted : Assignment.Admissible (names h) e)
    (source : Negative (names h) (chart selector) (atom 4 i y) e) :
    ∃ x, names h x ∧ chart selector i y e x ∧
      ∃ v, Assignment.Change e i x v ∧
        Negative (names h) (chart selector) y v := by
  obtain ⟨p,s,live,forced⟩ := negativeIff.mp source
  obtain ⟨r,t,large,keep,closed⟩ :=
    selfSaturated live admitted (S (atom 4 i y))
  by_cases marked : mark t (atom 4 i y) e
  · obtain ⟨x,domain,can,v,next,negative⟩ := large.counter marked
    exact ⟨x,domain,can,v,next.1,negative⟩
  · obtain ⟨x,value⟩ := Diagonal.existsLookup e i
    have negative := large.negative
      (bodyFalse large admitted closed marked (forced.mono keep))
    exact ⟨x,admitted i x value,Tower.available i y e i x value,e,
      ⟨value,fun _ _ _ read => read⟩,negative⟩

#print axioms counterChange
end LTF.RULES.SelfInner
