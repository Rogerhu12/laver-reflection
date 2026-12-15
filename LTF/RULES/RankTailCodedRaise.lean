import LTF.RULES.RankTailWindowLaws

/-! The actual finite maximum consumes a conditionally least chosen
key. The only remaining inputs are negative-source exclusion and
the chosen instance/self targets at their literal query window.
All other lower observations and current distribution rows are proved. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z i sourceBody sourceEnv : M}

theorem Best.noConditionalRaise
    (best : Best h p s plan top bound z)
    (selected : Conditional.BoundedMinimal (Terminal z) h i sourceBody sourceEnv)
    (lower : lt selected.degree top) (small : lt selected.key bound)
    (safeSource : ¬ Windows.Source h s plan top selected.key)
    (instances : ∀ x y a d e window, Lookup plan selected.degree window →
      lt (pair (KeyTruth.instCode x a d) e) window →
      Assignment.Admissible (names h) e →
      WF a → Safe x y a → Subst x y a d →
      Key.Graph (num 0) e (atom 4 x a) selected.key →
      Truncate.Read (Terminal z) d e)
    (self : ∀ x a e window, Lookup plan selected.degree window →
      lt (pair (atom 4 x a) e) window →
      Assignment.Admissible (names h) e → WF a →
      Key.Graph (num 0) e (atom 4 x a) selected.key →
      Truncate.Read (Terminal z) a e) : False := by
  have formed := RawTree.wfAllIntro i selected.descendant.1
  have degree := selected.descendant.2.2.1
  have universal : Truncate.Universal selected.key :=
    Truncate.universalKey selected.graph
  obtain ⟨fresh,candidate,matching⟩ :=
    best.member.windowRecode universal small safeSource (r := selected.degree)
  have same : Terminal fresh =
      WindowPatch.Terminal (Terminal z) h p plan top selected.degree selected.key :=
    funext fun key => propext (matching key)
  have chosenAt : UniversalAt selected.degree selected.key :=
    ⟨universal,atom 4 i selected.body,sourceEnv,formed,selected.graph,degree⟩
  apply best.noKeyImprovement candidate lower small chosenAt
  · intro q earlier
    rw [same]
    exact (WindowLaws.below (h := h) (p := p) (plan := plan) (top := top)
      (terminalDefined z) formed degree selected.graph earlier).symm
  · intro q earlier key _ represented
    obtain ⟨_,c,e,wf,graph,rank⟩ := represented
    have low : Patch.Low selected.degree key :=
      ⟨c,e,q,wf,graph,rank,.inl earlier⟩
    have different : key ≠ selected.key := by
      intro equal
      have ranks := Key.measureCoincide formed selected.graph
        (equal ▸ graph) degree rank
      rw [← ranks] at earlier
      exact lt_irrefl _ earlier
    constructor
    · exact fun yes => (matching key).mpr (.inl ⟨yes,.inr (.inl low)⟩)
    · intro yes
      rcases (matching key).mp yes with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
  · intro valid
    rw [same]
    apply WindowLaws.same (terminalDefined z) formed degree selected.graph
      instances self
    · intro j a b e wa wb absent graph
      exact selected.ownDistributionOfAgreement (terminalDefined z)
        (WindowPatch.terminalDefined (terminalDefined z)
          h p plan top selected.degree selected.key)
        (fun _ _ member => WindowPatch.lowerRead
          (terminalDefined z) formed degree selected.graph member)
        wa wb absent graph
    · exact valid
  · intro key _ represented yes
    obtain ⟨_,c,e,wf,graph,rank⟩ := represented
    exact (matching key).mpr (.inl ⟨yes,.inr (.inl
      ⟨c,e,selected.degree,wf,graph,rank,le_refl _⟩)⟩)
  · intro yes
    exact selected.descendant.2.2.2.1
      ((readLeaf ⟨i,selected.body,.inr (.inr rfl)⟩ selected.graph).mpr yes)
  · exact (matching selected.key).mpr (.inr rfl)

#print axioms Best.noConditionalRaise
end LTF.RULES.RankTail.Coded
