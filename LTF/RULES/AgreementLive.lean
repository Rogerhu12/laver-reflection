import LTF.RULES.AgreementSigns
import LTF.RULES.RankPersistent

/-! Exact finite images at a common environment. Each source leaf
must agree there on its actual free variables and satisfy the proved
order-and-archive relation. All images share one persistent support;
arbitrary source masks are not asserted to map to masks. -/
namespace LTF.RULES.AgreementLive
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s cut f q r a c e bound : M} {P : Prop}

def Eligible (cut f c e : M) :=
  lt c cut ∧ WF c ∧ EnvironmentOrder.Relation cut e f ∧
    DistAgreement.Agree c e f

theorem eligibleDefined (cut f : M) : Definable₂ (Eligible cut f (M := M)) := by
  unfold Definable₂ Eligible
  exact dp_and (dp_lt (dt_var 0) (dt_const cut))
    (dp_and (app₁ NormImages.wfDefined (dt_var 0))
      (dp_and (app₃ EnvironmentOrder.relationDefined
        (dt_const cut) (dt_var 1) (dt_const f))
        (app₃ AgreementSigns.agreeDefined (dt_var 0) (dt_var 1) (dt_const f))))

def Image (p cut f q : M) :=
  ∀ c v, mark q c v ↔ v = f ∧ ∃ e, mark p c e ∧ Eligible cut f c e

/-- The formula and environment may be nonstandard. The finite output
is bounded by the real source bit code and the common target code. -/
theorem image (p cut f : M) : ∃ q, Image p cut f q := by
  let Q := fun z : M => ∃ c e,
    z = pair c f ∧ mark p c e ∧ Eligible cut f c e
  have defined : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_const f)))
      (dp_and (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
        (app₂ (eligibleDefined cut f) (dt_var 1) (dt_var 0)))
  obtain ⟨q,spec,_⟩ := Names.code_of defined (pair p (S f)) (by
    rintro z ⟨c,e,rfl,hit,_⟩
    exact pair_lt_pair
      (lt_trans (fst_lt_pair c e) (Names.bit_lt hit)) (lt_succ_self f))
  refine ⟨q,?_⟩
  intro c v
  change bit q (pair c v) ↔ _
  rw [spec]
  constructor
  · rintro ⟨a,e,eq,hit,eligible⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨rfl,e,hit,eligible⟩
  · rintro ⟨rfl,e,hit,eligible⟩
    exact ⟨c,e,rfl,hit,eligible⟩

theorem positiveImage
    (source : Stable.Live (names h) (chart selector) p s)
    (mapped : Image p cut f q) (hit : mark q c e) :
    Free.Positive (names h) (chart selector) c e := by
  obtain ⟨rfl,v,old,low,formed,relation,same⟩ := (mapped c e).mp hit
  exact (AgreementSigns.preserve formed low relation same).1
    (source.positive (Free.byPositive old))

theorem negativeImage
    (source : Stable.Live (names h) (chart selector) p s)
    (mapped : Image s cut f r) (hit : mark r c e) :
    Free.Negative (names h) (chart selector) c e := by
  obtain ⟨rfl,v,old,low,formed,relation,same⟩ := (mapped c e).mp hit
  exact (AgreementSigns.preserve formed low relation same).2
    (source.negative (Free.byNegative old))

theorem ofImages
    (source : Stable.Live (names h) (chart selector) p s)
    (left : Image p cut f q) (right : Image s cut f r) :
    Stable.Live (names h) (chart selector) q r := by
  apply Stable.Finite.marked q r
  · intro c v hit
    rcases hit with yes | no
    · obtain ⟨_,e,old,_⟩ := (left c v).mp yes
      exact source.leaf (.inl old)
    · obtain ⟨_,e,old,_⟩ := (right c v).mp no
      exact source.leaf (.inr old)
  · exact fun _ _ hit => positiveImage source left hit
  · exact fun _ _ hit => negativeImage source right hit

theorem batch
    (source : Stable.Live (names h) (chart selector) p s) (cut f : M) :
    ∃ q r, Image p cut f q ∧ Image s cut f r ∧
      Stable.Live (names h) (chart selector) q r := by
  obtain ⟨q,left⟩ := image p cut f
  obtain ⟨r,right⟩ := image s cut f
  exact ⟨q,r,left,right,ofImages source left right⟩

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative same := ⟨_,same.symm,rfl⟩
  implication same := ⟨_,_,same.symm,rfl,rfl⟩

/-- Other source leaves, including non-well-formed leaves, remain
in the original compatible table. Only the actual related family is
copied; its negation and implication children remain in that family. -/
theorem forces
    (live : Stable.Live (names h) (chart selector) p s)
    (left : Image p cut f q) (right : Image s cut f r)
    (formed : WF c) (low : lt c cut)
    (relation : EnvironmentOrder.Relation cut e f)
    (same : DistAgreement.Agree c e f)
    (source : Free.Forces p s c e P) : Free.Forces q r c f P := by
  intro t target
  obtain ⟨w,original,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d) (F := DistAgreement.Related e f)
    identityDefined (DistAgreement.defined e f) identityMap
    (fun _ related => DistAgreement.underNeg related)
    (fun _ _ related => DistAgreement.underImp related)
    (fun _ hit => live.leaf hit)
    (fun _ _ yes no => live.separate yes no)
    (fun _ _ small _ eq => eq ▸ small) target.1
    (fun a d small related _ eq => by
      subst d
      have eligible : Eligible cut f a e :=
        ⟨lt_of_le_of_lt (lt_succ.mp small) low,related.1,relation,related.2⟩
      exact ⟨fun hit => (target.2 a small).1
          ((left a f).mpr ⟨rfl,e,hit,eligible⟩),
        fun hit => (target.2 a small).2
          ((right a f).mpr ⟨rfl,e,hit,eligible⟩)⟩)
  exact (reads c c (lt_succ_self c) ⟨formed,same⟩ rfl).symm.trans
    (source w original)

/-- The very same two finite images retain every related consequence,
at all source environments meeting the relation. -/
theorem allForces
    (live : Stable.Live (names h) (chart selector) p s) (cut f : M) :
    ∃ q r, Image p cut f q ∧ Image s cut f r ∧
      Stable.Live (names h) (chart selector) q r ∧
      ∀ c e, Eligible cut f c e →
        (Free.Forces p s c e True → Free.Forces q r c f True) ∧
        (Free.Forces p s c e False → Free.Forces q r c f False) := by
  obtain ⟨q,r,left,right,target⟩ := batch live cut f
  exact ⟨q,r,left,right,target,fun c e eligible =>
    ⟨fun yes => forces live left right eligible.2.1 eligible.1
      eligible.2.2.1 eligible.2.2.2 yes,
     fun no => forces live left right eligible.2.1 eligible.1
      eligible.2.2.1 eligible.2.2.2 no⟩⟩

theorem closedImages (closed : RankPersistent.Closed bound p s)
    (left : Image p cut f q) (right : Image s cut f r) :
    RankPersistent.Closed bound q r := by
  intro c e hit
  rcases hit with yes | no
  · obtain ⟨_,v,old,_⟩ := (left c e).mp yes
    exact closed c v (.inl old)
  · obtain ⟨_,v,old,_⟩ := (right c e).mp no
    exact closed c v (.inr old)

theorem rankedBatch
    (live : Stable.Live (names h) (chart selector) p s)
    (closed : RankPersistent.Closed bound p s) (cut f : M) :
    ∃ q r, Image p cut f q ∧ Image s cut f r ∧
      RankPersistent.RankedLive (names h) (chart selector) bound q r := by
  obtain ⟨q,r,left,right,target⟩ := batch live cut f
  exact ⟨q,r,left,right,
    RankPersistent.fromClosed target (closedImages closed left right)⟩

theorem certificate
    (live : Stable.Live (names h) (chart selector) p s)
    (left : Image p cut f q) (right : Image s cut f r)
    (formed : WF c) (low : lt c cut)
    (relation : EnvironmentOrder.Relation cut e f)
    (same : DistAgreement.Agree c e f)
    (source : Free.Forces p s c e P) (b : M) :
    ∃ u v, Free.Mask (names h) (chart selector) b u v ∧
      Free.Includes q r u v ∧ Free.Forces u v c f P := by
  obtain ⟨u,v,mask,keep⟩ := ofImages live left right b
  exact ⟨u,v,mask,keep,(forces live left right formed low relation same source).mono keep⟩

#print axioms image
#print axioms ofImages
#print axioms forces
#print axioms allForces
#print axioms rankedBatch
#print axioms certificate
end LTF.RULES.AgreementLive
