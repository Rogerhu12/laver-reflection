import LTF.TOP2.TablePair

/-!
# Transporting true answers without a graph-entry test

The two codes ¬¬p and (¬p → p) have the same truth value as p.
They have different tags, so at least one differs from the image of
the assignment. Its pair with the assignment has two recoverable
coordinates. This obtains a genuine target assignment even before
any transfer of the individual assignment entries is known.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry InOmega)
open LTF.B.EmbeddingFormula (tarski)
open LTF.H6.Atomic (Node Tagged)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {h : α → α}
    {n V W F S T p s : α}

private theorem alternate (d : Data r W) (lang : Language r n F) (hp : r p F) (u : α) :
    ∃ q, r q F ∧ u ≠ q ∧ ∀ V S s, FullTable r n V F S → Maps r s n V →
      (Entry r S q s ↔ Entry r S p s) := by
  let K := d.kit
  let a := K.pair (K.num 2) p
  let b := K.pair (K.num 2) a
  have na : Tagged r 2 a p := ⟨_,numeral K 2,K.pair_ok _ _⟩
  have nb : Tagged r 2 b a := ⟨_,numeral K 2,K.pair_ok _ _⟩
  have ha := lang.1.2.1 p a ⟨hp,na⟩
  by_cases eq : u = b
  · let c := K.pair (K.num 3) (K.pair a p)
    have tag : Tagged r 3 c (K.pair a p) := ⟨_,numeral K 3,K.pair_ok _ _⟩
    have node : Node r 3 c a p := ⟨_,K.pair_ok a p,tag⟩
    have ne : u ≠ c := by
      intro same
      have bc := eq.symm.trans same
      have tag' : Tagged r 3 b (K.pair a p) := bc.symm ▸ tag
      exact (by decide : (2 : Nat) ≠ 3) (tagged_inj nb tag').1
    refine ⟨c,lang.1.2.2.1 a p c ⟨ha,hp,node⟩,ne,?_⟩
    intro V S s table maps
    have rule := table.2 s maps
    rw [rule.2.2.2.1 a p c ⟨ha,hp,node⟩,rule.2.2.1 p a ⟨hp,na⟩]
    exact ⟨fun f => Classical.byContradiction fun no => no (f no),fun e _ => e⟩
  · refine ⟨b,lang.1.2.1 a b ⟨ha,nb⟩,eq,?_⟩
    intro V S s table maps
    have rule := table.2 s maps
    rw [rule.2.2.1 a b ⟨ha,nb⟩,rule.2.2.1 p a ⟨hp,na⟩]
    exact ⟨Classical.byContradiction,fun e no => no e⟩

namespace Motion
variable (move : Motion r V W h)
include move

/-- Only the shape of the members of the image table is needed here. -/
theorem movedDomain (nw : r n W) (inside : r V W) (fw : r F W) (sw : r S W)
    (source : FullTable r n V F S) : TableDomain r (h n) (h V) (h F) (h S) := by
  let θ := fun i : Nat => if i = 0 then n else if i = 1 then V else if i = 2 then F else S
  have small (i : Nat) : r (θ i) W := by
    unfold θ
    split
    · exact nw
    split
    · exact inside
    split <;> assumption
  have carry := move.truth θ small
  rw [holds_tarski,holds_tarski] at carry
  exact (carry source).1

/-- Return the assignment bound as well as its image. In particular,
one positive equality test suffices to obtain both bounds. -/
theorem answer (d : Data r W) (inside : r V W) (hn : InOmega r n)
    (fw : r F W) (sw : r S W) (lang : Language r n F)
    (source : FullTable r n V F S) (target : FullTable r n W F T)
    (image : ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s)
    (maps : Maps r s n V) (yes : Entry r S p s) :
    r s W ∧ Maps r (h s) n W ∧ Entry r T p (h s) := by
  have domain := move.movedDomain (d.rank.natural hn) inside fw sw source
  obtain ⟨q,hq,ne,equiv⟩ := alternate d lang (source.typed yes).1 (h s)
  obtain ⟨w,hw,pair⟩ := (equiv V S s source maps).mpr yes
  have ww := d.rank.closed S sw w hw
  have sent := move.member w S ww sw hw
  obtain ⟨a,b,_,_,post⟩ := domain (h w) sent
  have fixedLow (U : α) (base : RankBound r U) : r q U :=
    lang.2 U (base.generated hn) q hq
  obtain ⟨aq,value⟩ := move.coordinates d.rank fixedLow ww pair post
  have bq := value ne
  have hit : Entry r T q (h s) :=
    (image q _).mpr ⟨hq,h w,sent,aq ▸ bq ▸ post⟩
  have result := (target.typed hit).2
  refine ⟨(d.components ww pair).2,result,?_⟩
  exact (equiv W T (h s) target result).mp hit

end Motion

#print axioms Motion.answer
end LTF.TOP2.RangeCut
