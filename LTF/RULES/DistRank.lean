import LTF.RULES.RankBoolean

/-! The Boolean consequent of a distribution rule lies in the lower
leaf closure of its major universal. Its complete arithmetic degree
is not asserted to be smaller. -/
namespace LTF.RULES.DistRank
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {i a b r degree bound : M}

private theorem pairRight (x : M) {a b : M} (small : lt a b) :
    lt (pair x a) (pair x b) := by
  unfold pair
  exact mul_lt_mul_of_pos_left
    (succ_lt_succ (mul_lt_mul_of_pos_left small zero_lt_two)) (two_pow_pos x)

private theorem pairZero {a b : M} (small : lt a b) :
    lt (pair a (num 0)) (pair b (num 0)) := by
  simp only [pair,mul_zero,S,zero_add,mul_one]
  exact pow_lt_pow_two small

private theorem atomRight (tag : Nat) (i : M) {a b : M} (small : lt a b) :
    lt (atom tag i a) (atom tag i b) :=
  pairRight _ (pairRight _ (pairZero small))

theorem targetBelow
    (major : Degree (atom 4 i (atom 3 a b)) r)
    (target : Degree (atom 4 i b) degree) : lt degree r := by
  obtain ⟨u,d,rfl,adds,body⟩ := major.all
  obtain ⟨v,q,rfl,otherAdds,otherBody⟩ := target.all
  obtain ⟨x,y,rfl,_,right⟩ := body.imp
  have same := Norm.uniform
    (fun z => (adds z).trans (otherAdds z).symm) right otherBody
  rw [← same]
  exact atomRight 4 i (Choice.rightSmall 3 x y)

theorem antecedentBelow (wa : WF a) (wb : WF b)
    (major : Degree (atom 4 i (atom 3 a b)) r) (source : Degree a degree) : lt degree r := by
  obtain ⟨q,body⟩ := KeyDegree.total (atom 3 a b)
  obtain ⟨x,y,left,_,small,_⟩ := KeyDegree.implication body
  have same := KeyDegree.unique left source
  rw [same] at small
  exact lt_trans small (KeyDegree.forallBody (RawTree.wfImpIntro wa wb) major body)

theorem consequent (wa : WF a) (wb : WF b)
    (major : Degree (atom 4 i (atom 3 a b)) r) :
    RankBoolean.Hull r (atom 3 a (atom 4 i b)) := by
  obtain ⟨x,left⟩ := KeyDegree.total a
  obtain ⟨y,right⟩ := KeyDegree.total (atom 4 i b)
  exact RankBoolean.imply
    (RankBoolean.base ⟨wa,x,left,antecedentBelow wa wb major left⟩)
    (RankBoolean.base ⟨RawTree.wfAllIntro i wb,y,right,targetBelow major right⟩)

theorem consequentBelow (wa : WF a) (wb : WF b)
    (major : Degree (atom 4 i (atom 3 a b)) r) (room : le r bound) :
    RankBoolean.Hull bound (atom 3 a (atom 4 i b)) := by
  obtain ⟨x,left⟩ := KeyDegree.total a
  obtain ⟨y,right⟩ := KeyDegree.total (atom 4 i b)
  exact RankBoolean.imply
    (RankBoolean.base ⟨wa,x,left,lt_of_lt_of_le (antecedentBelow wa wb major left) room⟩)
    (RankBoolean.base ⟨RawTree.wfAllIntro i wb,y,right,
      lt_of_lt_of_le (targetBelow major right) room⟩)

variable {D : M → Prop} {W : Choice.Choices M} {p s : M}

/-- One actual lower support preserves the whole consequent at every
assignment, even when its composite code exceeds the boundary. -/
theorem prepare (source : Stable.Live D W p s) (wa : WF a) (wb : WF b)
    (major : Degree (atom 4 i (atom 3 a b)) r) :
    ∃ u v, RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      RankPersistent.RankedLive D W r u v ∧
      ∀ e (P : Prop), Free.Forces p s (atom 3 a (atom 4 i b)) e P →
        Free.Forces u v (atom 3 a (atom 4 i b)) e P := by
  obtain ⟨u,v,left,right,live,kept⟩ := RankBoolean.prepare source r
  exact ⟨u,v,left,right,live,fun e P forced =>
    kept _ e P (consequent wa wb major) forced⟩

#print axioms targetBelow
#print axioms antecedentBelow
#print axioms consequent
#print axioms prepare
end LTF.RULES.DistRank
