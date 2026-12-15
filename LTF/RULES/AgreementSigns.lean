import LTF.RULES.EnvironmentOrder
import LTF.RULES.LiveFinite
import LTF.RULES.NormShape
import LTF.RULES.DistAgreement

/-! Directed transfer through different environments that agree on the
actual free variables. Target coordinate domination supplies every
least-update numerical bound, while the high archive preserves the
all-level part of the unchanged selector. -/
namespace LTF.RULES.AgreementSigns
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h c e f p s : M}

private def View (p cut e f out : M) :=
  ∀ a v, mark out a v ↔ v = f ∧ lt a cut ∧ DistAgreement.Related e f a ∧ mark p a e

private theorem view (p cut e f : M) : ∃ out, View p cut e f out := by
  let P := fun z : M => ∃ a, z = pair a f ∧ lt a cut ∧ DistAgreement.Related e f a ∧ mark p a e
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_const f)))
      (dp_and (dp_lt (dt_var 0) (dt_const cut))
        (dp_and (app₁ (DistAgreement.defined e f) (dt_var 0))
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
    (formed : DistAgreement.Related e f c) (notLeaf : ¬ Free.Leaf c)
    (move : ∀ a, lt a c → DistAgreement.Related e f a →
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
    (R := fun a d : M => a = d) (F := DistAgreement.Related e f)
    identityDefined (DistAgreement.defined e f) identityMap
    (fun _ wf => DistAgreement.underNeg wf) (fun _ _ wf => DistAgreement.underImp wf)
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
    (formed : DistAgreement.Related e f c) (notLeaf : ¬ Free.Leaf c)
    (move : ∀ a, lt a c → DistAgreement.Related e f a →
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
  ∀ cut e f, WF c → lt c cut → EnvironmentOrder.Relation cut e f →
    DistAgreement.Agree c e f →
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c f)

theorem agreeDefined : Definable₃ (DistAgreement.Agree (M := M)) := by
  unfold Definable₃ DistAgreement.Agree
  apply dp_all
  apply dp_imp
  · exact app₂ (RawRec.runDef (M := M) B.Raw.free)
      (dt_pair (dt_var 0) (dt_var 1)) (dt_const (num 1))
  apply dp_all
  exact dp_iff
    (Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0))
    (Assignment.dpLookup (dt_var 4) (dt_var 1) (dt_var 0))

private theorem movesDefined (h : M) : Definable (Moves h) := by
  unfold Definable Moves
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₁ NormImages.wfDefined (dt_var 3)
  apply dp_imp
  · exact dp_lt (dt_var 3) (dt_var 2)
  apply dp_imp
  · exact app₃ EnvironmentOrder.relationDefined (dt_var 2) (dt_var 1) (dt_var 0)
  apply dp_imp
  · exact app₃ agreeDefined (dt_var 3) (dt_var 1) (dt_var 0)
  exact dp_and
    (dp_imp
      (DistCode.positiveDef selector (dt_const h) (dt_var 3) (dt_var 1))
      (DistCode.positiveDef selector (dt_const h) (dt_var 3) (dt_var 0)))
    (dp_imp
      (DistCode.negativeDef selector (dt_const h) (dt_var 3) (dt_var 1))
      (DistCode.negativeDef selector (dt_const h) (dt_var 3) (dt_var 0)))

private theorem allMoves (h c : M) : Moves h c := by
  apply strong_induction_on c (movesDefined h)
  intro a ih cut e f formed fresh relation same
  obtain ⟨i,k,shape⟩ := RawTree.wfCases formed
  rcases shape with eq | eq | ⟨eq,child⟩ | ⟨eq,left,right⟩ | ⟨eq,child⟩
  · subst a
    have signs := SubstitutionEnv.equalityOfReads
      (D := names h) (W := chart selector)
      (same i (RawTree.freeEqLeft i k))
      (same k (RawTree.freeEqRight k i))
    exact ⟨signs.1.mp,signs.2.mp⟩
  · subst a
    have signs := SubstitutionEnv.membershipOfReads
      (D := names h) (W := chart selector)
      (same i (RawTree.freeMemLeft i k))
      (same k (RawTree.freeMemRight k i))
    exact ⟨signs.1.mp,signs.2.mp⟩
  · subst a
    apply boolean ⟨formed,same⟩ (fun leaf => leaf.notNeg rfl)
    intro q low related
    exact ih q low cut e f related.1 (lt_trans low fresh) relation related.2
  · subst a
    apply boolean ⟨formed,same⟩ (fun leaf => leaf.notImp rfl)
    intro q low related
    exact ih q low cut e f related.1 (lt_trans low fresh) relation related.2
  · subst a
    have binderLow : lt i cut := lt_trans (Choice.leftSmall 4 i k) fresh
    have lower := Choice.rightSmall 4 i k
    constructor
    · intro yes
      apply Free.genAt i
      intro x domain w target
      obtain ⟨v,source⟩ := Choice.nextExists e i x
      have moved := ih k lower cut v w child (lt_trans lower fresh)
        (relation.after binderLow (EnvironmentOrder.named domain) source target)
        (DistAgreement.underAll same source.1 target.1)
      exact moved.1 (Free.positiveInstance yes domain source)
    · intro no
      obtain ⟨x,domain,selected,v,source,bad⟩ := Free.selectorCounter no
      obtain ⟨w,target⟩ := Choice.nextExists f i x
      have moved := ih k lower cut v w child (lt_trans lower fresh)
        (relation.after binderLow (EnvironmentOrder.named domain) source target)
        (DistAgreement.underAll same source.1 target.1)
      exact Free.negativeAll domain (relation.selected selected) target (moved.2 bad)

/-- Free-variable agreement is sufficient only together with the
proved order and archive relation. The conclusion remains directed. -/
theorem preserve {cut : M} (formed : WF c) (low : lt c cut)
    (relation : EnvironmentOrder.Relation cut e f) (same : DistAgreement.Agree c e f) :
    (Free.Positive (names h) (chart selector) c e →
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e →
      Free.Negative (names h) (chart selector) c f) :=
  allMoves h c cut e f formed low relation same

#print axioms agreeDefined
#print axioms preserve
end LTF.RULES.AgreementSigns
