import LTF.RULES.RankTailLive
import LTF.RULES.RankPersistent

/-! Original persistent supports enter the strict-tail construction
after actual degree filtering. A WF formula's original Boolean force
is retained, even if its original support also contained non-WF
assertions. No new-mask consistency theorem is used in this bridge. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v c e bound : M} {P : Prop}

theorem fromRanked
    (source : RankPersistent.RankedLive (names h) (chart selector) bound p s) :
    Live h p s := by
  intro b
  obtain ⟨u,v,mask,keep,closed⟩ := source b
  exact ⟨u,v,ofOriginal mask (fun c e hit => (closed c e hit).1),keep⟩

theorem fromOriginalSlice (source : Stable.Live (names h) (chart selector) p s)
    (left : Slice p bound u) (right : Slice s bound v) : Live h u v :=
  fromRanked (RankPersistent.persistent source left right)

/-- The bound is derived from the actual finite supports and the
proved nonincrease of degree. The nonstandard codes need no external
enumeration or syntax induction. -/
theorem Live.fromOriginal (source : Stable.Live (names h) (chart selector) p s)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) : Live h p s := by
  let bound := S (add p s)
  have member (c e : M) (hit : mark p c e ∨ mark s c e) : Family bound c := by
    have wf := formed c e hit
    obtain ⟨r,degree⟩ := KeyDegree.total c
    have sourceSmall : lt c (add p s) := by
      rcases hit with yes | no
      · exact lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt yes))
          (le_add_right p s)
      · exact lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt no))
          (le_add_left p s)
    exact ⟨wf,r,degree,lt_trans
      (lt_of_le_of_lt (KeyDegree.nonincrease wf degree) sourceSmall)
      (lt_succ_self (add p s))⟩
  obtain ⟨u,left⟩ := RankSlice.clip p bound
  obtain ⟨v,right⟩ := RankSlice.clip s bound
  apply (fromOriginalSlice source left right).mono
  exact ⟨fun c e hit => left.keeps (member c e (.inl hit)) hit,
    fun c e hit => right.keeps (member c e (.inr hit)) hit⟩

/-- The input support may contain non-WF rows. Only the support
actually needed by this WF formula is retained in the output. -/
theorem originalForce (source : Stable.Live (names h) (chart selector) p s)
    (formed : WF c) (forced : Free.Forces p s c e P) :
    ∃ u v, Live h u v ∧ LocalForces u v c e P := by
  obtain ⟨r,degree⟩ := KeyDegree.total c
  obtain ⟨u,left⟩ := RankSlice.clip p (S r)
  obtain ⟨v,right⟩ := RankSlice.clip s (S r)
  have member : Family (S r) c := ⟨formed,r,degree,lt_succ_self r⟩
  exact ⟨u,v,fromOriginalSlice source left right,
    LocalForces.fromOriginal (RankPersistent.forces source left right member forced)⟩

#print axioms fromRanked
#print axioms Live.fromOriginal
#print axioms originalForce
end LTF.RULES.RankTail
