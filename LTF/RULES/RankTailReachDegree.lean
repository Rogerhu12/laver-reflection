import LTF.RULES.RankTailReachMask
import LTF.RULES.RankTailSeedMaximum

/-! Structural degree is inherited from an actual seed ancestor,
not merely bounded by that ancestor's raw formula code.  Thus a
fixed maximum seed degree bounds every retained universal parent,
even when the unpruned response contains higher auxiliary marks. -/
namespace LTF.RULES.RankTail.Dependency
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed reached c e degree seedP seedS u v bound : M}

theorem Codes.degreeAncestor (code : Codes h b p s seed reached)
    (hit : bit reached (pair c e)) (rank : Degree c degree) :
    ∃ root rootEnv rootDegree, bit seed (pair root rootEnv) ∧
      Degree root rootDegree ∧ le degree rootDegree := by
  let P := fun point : M => ∀ a f r, point = pair a f → Degree a r →
    ∃ root rootEnv rootDegree, bit seed (pair root rootEnv) ∧
      Degree root rootDegree ∧ le r rootDegree
  have defined : Definable P := by
    unfold Definable P le
    repeat' first
      | apply app₂ KeyDegree.defined
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have inherited : P (pair c e) := by
    apply InternalHorn.invariant defined (member := (code (pair c e)).mp hit)
    · intro point small selected a f r equal rank
      exact ⟨a,f,r,equal ▸ selected,rank,.inr rfl⟩
    · intro left right point small rule first second
      obtain ⟨parent,equal,edge⟩ := rule
      have same : left = parent := (pair_inj equal).1
      have previous : P parent := same ▸ first
      obtain ⟨i,body,parentDegree,env,x,updated,d,parentAt,pointAt,
        parentRank,request,next,marked,member,lowerCode⟩ := edge
      obtain ⟨root,rootEnv,rootDegree,selected,rootRank,above⟩ :=
        previous (atom 4 i body) env parentDegree parentAt parentRank
      obtain ⟨formed,childDegree,childRank,lower⟩ := member
      intro a f r pointIs rank
      have sameCode : a = d := (pair_inj (pointIs.symm.trans pointAt)).1
      subst a
      have sameDegree : r = childDegree := KeyDegree.unique rank childRank
      have smallDegree : le childDegree rootDegree := .inl (lt_of_lt_of_le lower above)
      exact ⟨root,rootEnv,rootDegree,selected,rootRank,sameDegree.symm ▸ smallDegree⟩
  exact inherited c e degree rfl rank

theorem Codes.strictDegreeAncestor (code : Codes h b p s seed reached)
    (hit : bit reached (pair c e)) (new : ¬ bit seed (pair c e))
    (rank : Degree c degree) :
    ∃ root rootEnv rootDegree, bit seed (pair root rootEnv) ∧
      Degree root rootDegree ∧ lt degree rootDegree := by
  obtain ⟨i,body,parentDegree,env,x,kept,parentRank,request,next,marked,member,small⟩ :=
    code.auxiliary hit new
  obtain ⟨root,rootEnv,rootDegree,selected,rootRank,above⟩ :=
    code.degreeAncestor kept parentRank
  obtain ⟨formed,childDegree,childRank,lower⟩ := member
  have same : degree = childDegree := KeyDegree.unique rank childRank
  exact ⟨root,rootEnv,rootDegree,selected,rootRank,
    same.symm ▸ lt_of_lt_of_le lower above⟩

theorem Pruned.degreeAncestor
    (part : Pruned h b p s seedP seedS u v)
    (nonAtomic : ¬ AtomicPrefix.Atomic c)
    (hit : mark u c e ∨ mark v c e) (rank : Degree c degree) :
    ∃ root rootEnv rootDegree, (mark seedP root rootEnv ∨ mark seedS root rootEnv) ∧
      Degree root rootDegree ∧ le degree rootDegree := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  have selected : Keep reached c e := hit.elim left.member right.member
  obtain ⟨root,rootEnv,rootDegree,marked,rootRank,below⟩ :=
    code.degreeAncestor (selected.resolve_left nonAtomic) rank
  exact ⟨root,rootEnv,rootDegree,(roots root rootEnv).mp marked,rootRank,below⟩

theorem Pruned.universalDegree {i body : M}
    (part : Pruned h b p s seedP seedS u v)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (hit : mark u (atom 4 i body) e ∨ mark v (atom 4 i body) e)
    (rank : Degree (atom 4 i body) degree) : le degree bound := by
  obtain ⟨seed,reached,roots,code,left,right⟩ := part
  have selected : Keep reached (atom 4 i body) e := hit.elim left.member right.member
  obtain ⟨root,rootEnv,rootDegree,marked,rootRank,below⟩ :=
    code.degreeAncestor selected.universal rank
  exact le_trans below (largest.member ((roots root rootEnv).mp marked) rootRank)

#print axioms Codes.degreeAncestor
#print axioms Codes.strictDegreeAncestor
#print axioms Pruned.degreeAncestor
#print axioms Pruned.universalDegree
end LTF.RULES.RankTail.Dependency
