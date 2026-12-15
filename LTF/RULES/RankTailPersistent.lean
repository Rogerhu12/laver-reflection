import LTF.RULES.RankTailDef
import LTF.RULES.RankPersistent
import LTF.RULES.LiveCollect

/-! Persistent new-mask supports with every challenge extension
confined to one strict degree family. Finite extraction retains this
actual condition on the extensions, not only on the seed. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s u v a d b k : M} {P : M → M → Prop}

def RankedLive (h r p s : M) :=
  ∀ b, ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧ RankPersistent.Closed r u v

theorem RankedLive.live (source : RankedLive h r p s) : Live h p s := by
  intro b
  obtain ⟨u,v,mask,keep,_⟩ := source b
  exact ⟨u,v,mask,keep⟩

theorem RankedLive.closed (source : RankedLive h r p s) : RankPersistent.Closed r p s := by
  obtain ⟨u,v,_,keep,closed⟩ := source (num 0)
  exact fun c e hit => closed c e (hit.imp (keep.1 c e) (keep.2 c e))

theorem RankedLive.mono (source : RankedLive h r p s) (keep : Free.Includes u v p s) :
    RankedLive h r u v := by
  intro b
  obtain ⟨a,d,mask,into,closed⟩ := source b
  exact ⟨a,d,mask,⟨fun c e hit => into.1 c e (keep.1 c e hit),
    fun c e hit => into.2 c e (keep.2 c e hit)⟩,closed⟩

theorem rankedPersistent (source : Live h p s)
    (left : Slice p r u) (right : Slice s r v) : RankedLive h r u v := by
  intro b
  obtain ⟨a,d,mask,keep⟩ := source b
  obtain ⟨a',positive⟩ := RankSlice.clip a r
  obtain ⟨d',negative⟩ := RankSlice.clip d r
  refine ⟨a',d',mask.clip positive negative,?_,RankPersistent.closed positive negative⟩
  exact ⟨fun c e hit => positive.keeps (left.member hit) (keep.1 c e (left.forget hit)),
    fun c e hit => negative.keeps (right.member hit) (keep.2 c e (right.forget hit))⟩

theorem rankedFromClosed (source : Live h p s) (closed : RankPersistent.Closed r p s) :
    RankedLive h r p s :=
  rankedPersistent source
    (fun c e => ⟨fun hit => ⟨hit,closed c e (.inl hit)⟩,fun hit => hit.1⟩)
    (fun c e => ⟨fun hit => ⟨hit,closed c e (.inr hit)⟩,fun hit => hit.1⟩)

theorem RankedLive.merge (first : RankedLive h r p s) (second : RankedLive h r u v) :
    ∃ a d, RankedLive h r a d ∧ Free.Includes p s a d ∧ Free.Includes u v a d := by
  obtain ⟨a,d,live,left,right⟩ := first.live.merge second.live
  obtain ⟨a',positive⟩ := RankSlice.clip a r
  obtain ⟨d',negative⟩ := RankSlice.clip d r
  refine ⟨a',d',rankedPersistent live positive negative,?_,?_⟩
  · exact ⟨fun c e hit => positive.keeps (first.closed c e (.inl hit)) (left.1 c e hit),
      fun c e hit => negative.keeps (first.closed c e (.inr hit)) (left.2 c e hit)⟩
  · exact ⟨fun c e hit => positive.keeps (second.closed c e (.inl hit)) (right.1 c e hit),
      fun c e hit => negative.keeps (second.closed c e (.inr hit)) (right.2 c e hit)⟩

theorem closedDefined (r : M) : Definable₂ (RankPersistent.Closed r) := by
  unfold Definable₂ RankPersistent.Closed
  repeat' first
    | apply app₁ (RankSlice.familyDefined r)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_or
    | apply dp_imp
    | apply dp_all

def RankedStage (h r : M) (P : M → M → Prop) (z b : M) :=
  ∃ p s, z = pair p s ∧ P p s ∧
    ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧ RankPersistent.Closed r u v

theorem rankedStageDefined (h r : M) (defined : Definable₂ P) :
    Definable₂ (RankedStage h r P) := by
  unfold Definable₂ RankedStage Free.Includes
  repeat' first
    | apply app₂ defined
    | apply app₂ (closedDefined r)
    | apply maskDef h
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem collectRanked (defined : Definable₂ P) (limit : M)
    (every : ∀ b, ∃ p s, lt p limit ∧ lt s limit ∧ P p s ∧
      ∃ u v, Mask h b u v ∧ Free.Includes p s u v ∧ RankPersistent.Closed r u v) :
    ∃ p s, RankedLive h r p s ∧ P p s := by
  have finite (b : M) : ∃ z, lt z (pair limit limit) ∧ RankedStage h r P z b := by
    obtain ⟨p,s,left,right,property,u,v,mask,keep,closed⟩ := every b
    exact ⟨pair p s,pair_lt_pair left right,p,s,rfl,property,u,v,mask,keep,closed⟩
  have lower (z b k : M) (small : le k b) :
      RankedStage h r P z b → RankedStage h r P z k := by
    rintro ⟨p,s,equal,property,u,v,mask,keep,closed⟩
    exact ⟨p,s,equal,property,u,v,weakenBound mask small,keep,closed⟩
  obtain ⟨z,_,persistent⟩ := Choice.persistent
    (rankedStageDefined h r defined) lower (pair limit limit) finite
  obtain ⟨p,s,equal,property,_⟩ := persistent (num 0)
  refine ⟨p,s,?_,property⟩
  intro b
  obtain ⟨a,d,other,_,u,v,mask,keep,closed⟩ := persistent b
  obtain ⟨sameLeft,sameRight⟩ := pair_inj (equal.symm.trans other)
  subst a d
  exact ⟨u,v,mask,keep,closed⟩

#print axioms rankedPersistent
#print axioms RankedLive.merge
#print axioms collectRanked
end LTF.RULES.RankTail
