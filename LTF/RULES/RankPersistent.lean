import LTF.RULES.RankSlice
import LTF.RULES.LiveExtract

/-! Fixed persistent supports can be filtered by structural degree.
Every challenge still has an actual mask extension confined to that
same lower family. The filtering also preserves all Boolean forcing
in the family, at all assignments, without assuming a source mask. -/
namespace LTF.RULES.RankPersistent
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {p s u v c e bound b : M} {P : Prop}

def Closed (bound p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e → Family bound c

def RankedLive (D : M → Prop) (W : Choice.Choices M) (bound p s : M) :=
  ∀ b, ∃ u v, Free.Mask D W b u v ∧ Free.Includes p s u v ∧ Closed bound u v

theorem RankedLive.live (source : RankedLive D W bound p s) : Stable.Live D W p s := by
  intro b
  obtain ⟨u,v,mask,inc,_⟩ := source b
  exact ⟨u,v,mask,inc⟩

theorem closed (left : Slice p bound u) (right : Slice s bound v) : Closed bound u v :=
  fun _ _ hit => hit.elim left.member right.member

/-- The extensions, not just the fixed seed, exclude every code outside
the chosen lower-degree family. -/
theorem persistent (source : Stable.Live D W p s)
    (left : Slice p bound u) (right : Slice s bound v) : RankedLive D W bound u v := by
  intro b
  obtain ⟨p',s',mask,inc⟩ := source b
  obtain ⟨u',positive⟩ := RankSlice.clip p' bound
  obtain ⟨v',negative⟩ := RankSlice.clip s' bound
  refine ⟨u',v',RankSlice.mask mask positive negative,?_,closed positive negative⟩
  constructor
  · intro c e hit
    exact positive.keeps (left.member hit) (inc.1 c e (left.forget hit))
  · intro c e hit
    exact negative.keeps (right.member hit) (inc.2 c e (right.forget hit))

/-- A live support already confined to the family has actual extensions
in that same family without changing its seed. -/
theorem fromClosed (source : Stable.Live D W p s) (family : Closed bound p s) :
    RankedLive D W bound p s :=
  persistent source
    (fun c e => ⟨fun hit => ⟨hit,family c e (.inl hit)⟩,fun hit => hit.1⟩)
    (fun c e => ⟨fun hit => ⟨hit,family c e (.inr hit)⟩,fun hit => hit.1⟩)

theorem RankedLive.closed (source : RankedLive D W bound p s) : Closed bound p s := by
  obtain ⟨u,v,_,inc,family⟩ := source (num 0)
  exact fun c e hit => family c e (hit.imp (inc.1 c e) (inc.2 c e))

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

/-- A live seed need not itself be a mask. Its leaf and separation
properties are sufficient to extend each lower-family completion. -/
theorem forces (source : Stable.Live D W p s)
    (left : Slice p bound u) (right : Slice s bound v)
    (member : Family bound c) (forced : Free.Forces p s c e P) :
    Free.Forces u v c e P := by
  intro t table
  obtain ⟨z,full,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d)
    identityDefined (RankSlice.familyDefined bound) identityMap
    (fun _ h => h.negative) (fun _ _ h => h.implication)
    (fun _ hit => source.leaf hit)
    (fun _ _ pos neg => source.separate pos neg)
    (fun _ _ low _ eq => eq ▸ low) table.1
    (fun q d small chosen _ eq => by
      subst d
      exact ⟨fun hit => (table.2 q small).1 (left.keeps chosen hit),
        fun hit => (table.2 q small).2 (right.keeps chosen hit)⟩)
  exact (reads c c (lt_succ_self c) member rfl).symm.trans (forced z full)

theorem prepare (source : Stable.Live D W p s) (bound : M) :
    ∃ u v, Slice p bound u ∧ Slice s bound v ∧ RankedLive D W bound u v ∧
      ∀ c e (P : Prop), Family bound c →
        Free.Forces p s c e P → Free.Forces u v c e P := by
  obtain ⟨u,left⟩ := RankSlice.clip p bound
  obtain ⟨v,right⟩ := RankSlice.clip s bound
  exact ⟨u,v,left,right,persistent source left right,
    fun _ _ _ member forced => forces source left right member forced⟩

/-- Every alias of the excluded root is absent at every assignment.
This applies directly to each challenge extension of RankedLive. -/
theorem Closed.excludesKey {f d key z : M}
    (support : Closed bound p s) (formed : WF c) (rank : Degree c bound)
    (first : Key.Graph (num 0) e c key) (second : Key.Graph (num 0) f d key) :
    ¬ (mark p d z ∨ mark s d z) := by
  intro hit
  obtain ⟨_,degree,graph,small⟩ := support d z hit
  have same : bound = degree := Key.measureCoincide formed first second rank graph
  rw [← same] at small
  exact lt_irrefl _ small

theorem RankedLive.withoutRoot {f d key : M}
    (source : RankedLive D W bound p s) (formed : WF c) (rank : Degree c bound)
    (first : Key.Graph (num 0) e c key) (second : Key.Graph (num 0) f d key) (b : M) :
    ∃ u v, Free.Mask D W b u v ∧ Free.Includes p s u v ∧ Closed bound u v ∧
      ∀ z, ¬ (mark u d z ∨ mark v d z) := by
  obtain ⟨u,v,mask,inc,family⟩ := source b
  exact ⟨u,v,mask,inc,family,fun _ => family.excludesKey formed rank first second⟩

#print axioms persistent
#print axioms forces
#print axioms prepare
#print axioms RankedLive.withoutRoot
end LTF.RULES.RankPersistent
