import LTF.RULES.PaddingOrder
import LTF.RULES.LiveFinite
import LTF.RULES.NormShape
import LTF.H6.FreeInversion

/-! Original global signs survive fresh padding whose root code does
not decrease.  Every later pair of least updates inherits the needed
order from PaddingOrder.erase.  The Boolean step collects one fixed
target support; it does not split a true implication into a choice of
one true child, nor transport an arbitrary finite mask. -/
namespace LTF.RULES.PaddingSigns
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h c e f p s : M}

private def View (p cut e f out : M) :=
  ∀ a v, mark out a v ↔ v = f ∧ lt a cut ∧ WF a ∧ mark p a e

private theorem view (p cut e f : M) : ∃ out, View p cut e f out := by
  let P := fun z : M => ∃ a, z = pair a f ∧ lt a cut ∧ WF a ∧ mark p a e
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_const f)))
      (dp_and (dp_lt (dt_var 0) (dt_const cut))
        (dp_and (app₁ NormImages.wfDefined (dt_var 0))
          (dp_mark (dt_const p) (dt_var 0) (dt_const e))))
  obtain ⟨out,spec,_⟩ := Names.code_of defined (pair cut (S f)) (by
    rintro z ⟨a,rfl,low,_,_⟩
    exact pair_lt_pair low (lt_succ_self f))
  refine ⟨out,?_⟩
  intro a v
  change bit out (pair a v) ↔ _
  rw [spec]
  constructor
  · rintro ⟨b,eq,low,formed,hit⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨rfl,low,formed,hit⟩
  · rintro ⟨rfl,low,formed,hit⟩
    exact ⟨a,rfl,low,formed,hit⟩

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

private theorem booleanForces {P : Prop}
    (formed : WF c) (notLeaf : ¬ Free.Leaf c)
    (move : ∀ a, lt a c → WF a →
      (Free.Positive (names h) (chart selector) a e →
        Free.Positive (names h) (chart selector) a f) ∧
      (Free.Negative (names h) (chart selector) a e →
        Free.Negative (names h) (chart selector) a f))
    (source : Stable.Live (names h) (chart selector) p s)
    (forced : Free.Forces p s c e P) :
    ∃ q r, Stable.Live (names h) (chart selector) q r ∧
      Free.Forces q r c f P := by
  obtain ⟨q,left⟩ := view p c e f
  obtain ⟨r,right⟩ := view s c e f
  have leaf : ∀ a v, mark q a v ∨ mark r a v → Free.Leaf a := by
    intro a v own
    rcases own with hit | hit
    · obtain ⟨_,_,_,old⟩ := (left a v).mp hit
      exact source.leaf (.inl old)
    · obtain ⟨_,_,_,old⟩ := (right a v).mp hit
      exact source.leaf (.inr old)
  have positive : ∀ a v, mark q a v →
      Free.Positive (names h) (chart selector) a v := by
    intro a v hit
    obtain ⟨rfl,small,wf,old⟩ := (left a v).mp hit
    exact (move a small wf).1 (source.positive (Free.byPositive old))
  have negative : ∀ a v, mark r a v →
      Free.Negative (names h) (chart selector) a v := by
    intro a v hit
    obtain ⟨rfl,small,wf,old⟩ := (right a v).mp hit
    exact (move a small wf).2 (source.negative (Free.byNegative old))
  refine ⟨q,r,Stable.Finite.marked q r leaf positive negative,?_⟩
  intro t table
  obtain ⟨w,original,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d) (F := WF)
    identityDefined NormImages.wfDefined identityMap
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => source.leaf hit)
    (fun _ _ yes no => source.separate yes no)
    (fun _ _ low _ eq => eq ▸ low) table.1
    (fun a d low wf terminal eq => by
      subst d
      have strict : lt a c :=
        (lt_succ.mp low).resolve_right (fun eq => notLeaf (eq ▸ terminal))
      exact ⟨fun hit => (table.2 a low).1
          ((left a f).mpr ⟨rfl,strict,wf,hit⟩),
        fun hit => (table.2 a low).2
          ((right a f).mpr ⟨rfl,strict,wf,hit⟩)⟩)
  exact (reads c c (lt_succ_self c) formed rfl).symm.trans (forced w original)

private theorem boolean
    (formed : WF c) (notLeaf : ¬ Free.Leaf c)
    (move : ∀ a, lt a c → WF a →
      (Free.Positive (names h) (chart selector) a e →
        Free.Positive (names h) (chart selector) a f) ∧
      (Free.Negative (names h) (chart selector) a e →
        Free.Negative (names h) (chart selector) a f)) :
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c f) := by
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp yes
    obtain ⟨q,r,target,kept⟩ := booleanForces formed notLeaf move live forced
    exact target.positive kept
  · intro no
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp no
    obtain ⟨q,r,target,kept⟩ := booleanForces formed notLeaf move live forced
    exact target.negative kept

private def Moves (h c : M) :=
  ∀ j z e f, WF c → lt c j → le (num 1) z →
    PaddingOrder.Relation j z e f →
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c f)

private theorem movesDefined (h : M) : Definable (Moves h) := by
  unfold Definable Moves
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₁ NormImages.wfDefined (dt_var 4)
  apply dp_imp
  · exact dp_lt (dt_var 4) (dt_var 3)
  apply dp_imp
  · exact dp_or (dp_lt (dt_const (num 1)) (dt_var 2))
      (dp_eq (dt_const (num 1)) (dt_var 2))
  apply dp_imp
  · exact app₄ PaddingOrder.relationDefined
      (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)
  exact dp_and
    (dp_imp
      (DistCode.positiveDef selector (dt_const h) (dt_var 4) (dt_var 1))
      (DistCode.positiveDef selector (dt_const h) (dt_var 4) (dt_var 0)))
    (dp_imp
      (DistCode.negativeDef selector (dt_const h) (dt_var 4) (dt_var 1))
      (DistCode.negativeDef selector (dt_const h) (dt_var 4) (dt_var 0)))

private theorem different {i j : M} (small : lt i j) : i ≠ j := by
  intro eq
  rw [eq] at small
  exact lt_irrefl _ small

private theorem allMoves (h c : M) : Moves h c := by
  apply strong_induction_on c (movesDefined h)
  intro a ih slot z e f formed fresh positive relation
  obtain ⟨i,k,shape⟩ := RawTree.wfCases formed
  rcases shape with eq | eq | ⟨eq,child⟩ | ⟨eq,left,right⟩ | ⟨eq,child⟩
  · subst a
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e k
    have fi := relation.2.1.2 i
      (different (lt_trans (Choice.leftSmall 0 i k) fresh)) x hx
    have fk := relation.2.1.2 k
      (different (lt_trans (Choice.rightSmall 0 i k) fresh)) y hy
    have old := Free.equality (D := names h) (W := chart selector) hx hy
    have new := Free.equality (D := names h) (W := chart selector) fi fk
    exact ⟨fun yes => new.1.mpr (old.1.mp yes),
      fun no => new.2.mpr (old.2.mp no)⟩
  · subst a
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e k
    have fi := relation.2.1.2 i
      (different (lt_trans (Choice.leftSmall 1 i k) fresh)) x hx
    have fk := relation.2.1.2 k
      (different (lt_trans (Choice.rightSmall 1 i k) fresh)) y hy
    have old := Free.membership (D := names h) (W := chart selector) hx hy
    have new := Free.membership (D := names h) (W := chart selector) fi fk
    exact ⟨fun yes => new.1.mpr (old.1.mp yes),
      fun no => new.2.mpr (old.2.mp no)⟩
  · subst a
    apply boolean formed (fun leaf => leaf.notNeg rfl)
    intro q low wf
    exact ih q low slot z e f wf (lt_trans low fresh) positive relation
  · subst a
    apply boolean formed (fun leaf => leaf.notImp rfl)
    intro q low wf
    exact ih q low slot z e f wf (lt_trans low fresh) positive relation
  · subst a
    have apart : i ≠ slot :=
      different (lt_trans (Choice.leftSmall 4 i k) fresh)
    have lower := Choice.rightSmall 4 i k
    constructor
    · intro yes
      apply Free.genAt i
      intro x domain w target
      obtain ⟨v,source⟩ := Choice.nextExists e i x
      have moved := ih k lower slot z v w child (lt_trans lower fresh)
        positive (relation.after positive apart source target)
      exact moved.1 (Free.positiveInstance yes domain source)
    · intro no
      obtain ⟨x,domain,selected,v,source,bad⟩ := Free.selectorCounter no
      obtain ⟨w,target⟩ := Choice.nextExists f i x
      have moved := ih k lower slot z v w child (lt_trans lower fresh)
        positive (relation.after positive apart source target)
      exact Free.negativeAll domain (relation.selected selected) target (moved.2 bad)

/-- Both original global polarities transfer in the same direction.
The target can gain an additional polarity at a previously undecided
formula, so no converse or fresh-variable equivalence is asserted. -/
theorem preserve {j z : M} (formed : WF c) (fresh : lt c j)
    (positive : le (num 1) z) (relation : PaddingOrder.Relation j z e f) :
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c f) :=
  allMoves h c j z e f formed fresh positive relation

#print axioms preserve
end LTF.RULES.PaddingSigns
