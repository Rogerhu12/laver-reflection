import LTF.RULES.RankTailPersistent
import LTF.RULES.LiveSlice

/-! Local forcing depends only on source signs at the actual query
assignment below the actual formula cutoff. A bounded projection
therefore retains its force and can be extracted persistently while
the witnessing masks remain strictly below the parent degree. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s u v a d c e f i x b : M} {P : Prop}

theorem LocalForces.localize (forced : LocalForces p s c e P)
    (left : Stable.Slice p (S c) e u) (right : Stable.Slice s (S c) e v) :
    LocalForces u v c e P := by
  intro t table
  apply forced t
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro q small
  exact ⟨fun hit => (table.1.2 q small).1 ((left q e).mpr ⟨rfl,small,hit⟩),
    fun hit => (table.1.2 q small).2 ((right q e).mpr ⟨rfl,small,hit⟩)⟩

/-- The bounded seed need not itself be a mask. Every challenge has
an actual closed mask extension of that same seed. -/
theorem extractLocal
    (defined : Definable₂ (fun p s : M => LocalForces p s c e P))
    (every : ∀ b, ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      LocalForces p s c e P) :
    ∃ p s, RankedLive h r p s ∧ LocalForces p s c e P := by
  apply collectRanked defined (Stable.sliceLimit (S c) e)
  intro b
  obtain ⟨p,s,mask,closed,forced⟩ := every b
  obtain ⟨u,positiveBound,left⟩ := Stable.slice p (S c) e
  obtain ⟨v,negativeBound,right⟩ := Stable.slice s (S c) e
  exact ⟨u,v,positiveBound,negativeBound,forced.localize left right,
    p,s,mask,Stable.slicesInclude left right,closed⟩

theorem extractTrue
    (every : ∀ b, ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      LocalForces p s c e True) :
    ∃ p s, RankedLive h r p s ∧ LocalForces p s c e True := by
  have defined : Definable₂ (fun p s : M => LocalForces p s c e True) := by
    unfold Definable₂
    exact localTrueDef (dt_var 0) (dt_var 1) (dt_const c) (dt_const e)
  exact extractLocal defined every

theorem extractFalse
    (every : ∀ b, ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      LocalForces p s c e False) :
    ∃ p s, RankedLive h r p s ∧ LocalForces p s c e False := by
  have defined : Definable₂ (fun p s : M => LocalForces p s c e False) := by
    unfold Definable₂
    exact localFalseDef (dt_var 0) (dt_var 1) (dt_const c) (dt_const e)
  exact extractLocal defined every

/-- An actually asserted persistent parent supplies a genuine
strictly lower persistent certificate for each actual body update.
This does not assume a general rank-elimination theorem. -/
theorem positiveBody (source : Live h p s)
    (positive : mark p (atom 4 i a) e) (rank : Degree (atom 4 i a) r)
    (domain : names h x) (next : Next e i x f) :
    ∃ u v, RankedLive h r u v ∧ LocalForces u v a f True := by
  apply extractTrue
  intro b
  obtain ⟨u,v,mask,keep⟩ := source (add b (S x))
  have small : lt x (add b (S x)) :=
    lt_of_lt_of_le (lt_succ_self x) (le_add_left b (S x))
  obtain ⟨g,step,left,right,positiveSlice,negativeSlice,forced⟩ :=
    ((mask (atom 4 i a) e (.inl (keep.1 _ _ positive))).2.2.2
      i a r rfl rank).1 (keep.1 _ _ positive) x (.inl small) domain
  have same : g = f := Choice.nextUnique step next
  subst g
  exact ⟨left,right,
    weakenBound (mask.clip positiveSlice negativeSlice) (le_add_right b (S x)),
    RankPersistent.closed positiveSlice negativeSlice,forced⟩

/-- A fixed raw query has a uniform code bound on every support
entry which can affect its local force. This bound is independent of
the assignment and of the sizes of the discarded source certificates.
It is a raw-code bound, not the smaller structural parent degree. -/
theorem localRankBound (source : Live h p s) (forced : LocalForces p s c e P) :
    ∃ u v, RankedLive h (S c) u v ∧ LocalForces u v c e P := by
  obtain ⟨u,_,left⟩ := Stable.slice p (S c) e
  obtain ⟨v,_,right⟩ := Stable.slice s (S c) e
  have live : Live h u v := source.mono (Stable.slicesInclude left right)
  have closed : RankPersistent.Closed (S c) u v := by
    intro q f hit
    have small : lt q (S c) :=
      hit.elim (fun yes => ((left q f).mp yes).2.1)
        (fun no => ((right q f).mp no).2.1)
    have wf : LTF.LA2.Checker.WF q := source.formed
      (hit.imp (fun yes => ((left q f).mp yes).2.2)
        (fun no => ((right q f).mp no).2.2))
    obtain ⟨r,degree⟩ := KeyDegree.total q
    exact ⟨wf,r,degree,lt_of_le_of_lt (KeyDegree.nonincrease wf degree) small⟩
  exact ⟨u,v,rankedFromClosed live closed,forced.localize left right⟩

#print axioms localRankBound
#print axioms LocalForces.localize
#print axioms extractLocal
#print axioms positiveBody
end LTF.RULES.RankTail
