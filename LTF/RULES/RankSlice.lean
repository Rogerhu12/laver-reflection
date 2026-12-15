import LTF.RULES.KeyDegree
import LTF.RULES.CodeMap
import LTF.RULES.RawFormation

/-! Filter supports by the proved structural degree, not by the
arithmetic spelling of a substituted formula. Boolean forcing is
local to this family. In particular a universal cannot certify its
own body through its own mark after this filtering. -/
namespace LTF.RULES.RankSlice
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {p s u v b c e bound larger i a d x y r : M} {P : Prop}

def Family (bound c : M) := WF c ∧ ∃ r, Degree c r ∧ lt r bound

theorem familyDefined (bound : M) : Definable (Family bound) := by
  unfold Definable Family
  apply dp_and
  · exact app₁ NormImages.wfDefined (dt_var 0)
  · apply dp_ex
    exact dp_and (app₂ KeyDegree.defined (dt_var 1) (dt_var 0))
      (dp_lt (dt_var 0) (dt_const bound))

theorem Family.mono (member : Family bound c) (room : le bound larger) :
    Family larger c := by
  obtain ⟨wf,r,rank,small⟩ := member
  exact ⟨wf,r,rank,lt_of_lt_of_le small room⟩

theorem Family.negative (member : Family bound (negCode c)) : Family bound c := by
  obtain ⟨wf,r,rank,small⟩ := member
  obtain ⟨s,child,lower⟩ := KeyDegree.negative rank
  exact ⟨NormImages.wfNeg wf,s,child,lt_trans lower small⟩

theorem Family.implication (member : Family bound (atom 3 a d)) :
    Family bound a ∧ Family bound d := by
  obtain ⟨wf,r,rank,small⟩ := member
  obtain ⟨s,t,left,right,ls,lt⟩ := KeyDegree.implication rank
  have formed := NormImages.wfImp wf
  exact ⟨⟨formed.1,s,left,lt_trans ls small⟩,
    ⟨formed.2,t,right,lt_trans lt small⟩⟩

theorem Family.body (member : Family bound (atom 4 i a)) : Family bound a := by
  obtain ⟨wf,r,rank,small⟩ := member
  have formed := NormImages.wfAll wf
  obtain ⟨s,child⟩ := KeyDegree.total a
  exact ⟨formed,s,child,lt_trans (KeyDegree.forallBody formed rank child) small⟩

theorem Family.substitution (member : Family bound a)
    (safe : Safe x y a) (sub : Subst x y a d) : Family bound d := by
  obtain ⟨wf,r,left,small⟩ := member
  obtain ⟨s,right⟩ := KeyDegree.total d
  have same := KeyDegree.substitution wf safe sub left right
  exact ⟨RawTree.substWF wf sub,s,right,same ▸ small⟩

def Slice (p bound out : M) :=
  ∀ c e, mark out c e ↔ mark p c e ∧ Family bound c

theorem clip (p bound : M) : ∃ out, Slice p bound out := by
  let Q := fun z : M => ∃ c e, z = pair c e ∧ mark p c e ∧ Family bound c
  have dp : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_mark (dt_const p) (dt_var 1) (dt_var 0))
        (app₁ (familyDefined bound) (dt_var 1)))
  obtain ⟨out,spec,_⟩ := Names.code_of dp p (by
    rintro z ⟨c,e,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨out,?_⟩
  intro c e
  change bit out (pair c e) ↔ _
  rw [spec]
  constructor
  · rintro ⟨q,z,eq,hit,member⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨hit,member⟩
  · rintro ⟨hit,member⟩
    exact ⟨c,e,rfl,hit,member⟩

theorem Slice.forget (part : Slice p bound u) (hit : mark u c e) : mark p c e :=
  ((part c e).mp hit).1

theorem Slice.keeps (part : Slice p bound u)
    (member : Family bound c) (hit : mark p c e) : mark u c e :=
  (part c e).mpr ⟨hit,member⟩

theorem Slice.member (part : Slice p bound u) (hit : mark u c e) : Family bound c :=
  ((part c e).mp hit).2

theorem Slice.rootExcluded (part : Slice p r u) (root : Degree c r) : ¬ mark u c e := by
  intro hit
  obtain ⟨_,s,rank,small⟩ := part.member hit
  rw [KeyDegree.unique rank root] at small
  exact lt_irrefl _ small


/-- Exclusion holds for every source spelling with the same value
key as the root, at any assignment. Keeping only the literal root
out of the support would not suffice once aliases are identified. -/
theorem Slice.keyExcluded {f key d z : M}
    (part : Slice p r u) (formed : WF c) (root : Degree c r)
    (first : Key.Graph (num 0) e c key) (second : Key.Graph (num 0) f d key) :
    ¬ mark u d z := by
  intro hit
  obtain ⟨_,degree,rank,small⟩ := part.member hit
  have same : r = degree := Key.measureCoincide formed first second root rank
  rw [← same] at small
  exact lt_irrefl _ small

theorem Slice.mono (left : Slice p bound u) (right : Slice p larger v)
    (room : le bound larger) : ∀ c e, mark u c e → mark v c e :=
  fun _ _ hit => right.keeps ((left.member hit).mono room) (left.forget hit)

theorem Slice.compose (outer : Slice p larger u) (inner : Slice u bound v)
    (room : le bound larger) : Slice p bound v := by
  intro c e
  rw [inner,outer]
  constructor
  · rintro ⟨⟨hit,_⟩,member⟩
    exact ⟨hit,member⟩
  · rintro ⟨hit,member⟩
    exact ⟨⟨hit,member.mono room⟩,member⟩

theorem includes (left : Slice p bound u) (right : Slice s bound v) :
    Free.Includes u v p s :=
  ⟨fun _ _ hit => left.forget hit,fun _ _ hit => right.forget hit⟩

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

/-- Irrelevant high-degree marks can be removed from an original
Boolean forcing certificate. No interpretation of new logical
axioms or semantic invariance is assumed. -/
theorem forces (mask : Free.Mask D W b p s)
    (left : Slice p bound u) (right : Slice s bound v)
    (member : Family bound c) (forced : Free.Forces p s c e P) :
    Free.Forces u v c e P := by
  intro t table
  obtain ⟨z,full,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d)
    identityDefined (familyDefined bound) identityMap
    (fun _ h => h.negative) (fun _ _ h => h.implication)
    (fun q hit => mask.leaf q e hit)
    (fun q _ pos neg => Free.separate mask q e pos neg)
    (fun _ _ low _ eq => eq ▸ low) table.1
    (fun q d small chosen _ eq => by
      subst d
      exact ⟨fun hit => (table.2 q small).1 (left.keeps chosen hit),
        fun hit => (table.2 q small).2 (right.keeps chosen hit)⟩)
  exact (reads c c (lt_succ_self c) member rfl).symm.trans (forced z full)

theorem mask (source : Free.Mask D W b p s)
    (left : Slice p bound u) (right : Slice s bound v) :
    Free.Mask D W b u v := by
  intro c e hit
  have selected : Family bound c :=
    hit.elim (fun h => left.member h) (fun h => right.member h)
  have pos : mark u c e → mark p c e := fun h => left.forget h
  have neg : mark v c e → mark s c e := fun h => right.forget h
  obtain ⟨leaf,atoms,bind⟩ := source c e (hit.imp pos neg)
  refine ⟨leaf,?_,?_⟩
  · intro i j x y hx hy
    have old := atoms i j x y hx hy
    exact ⟨fun eq => ⟨fun h => (old.1 eq).1 (pos h),
        fun h => (old.1 eq).2 (neg h)⟩,
      fun eq => ⟨fun h => (old.2 eq).1 (pos h),
        fun h => (old.2 eq).2 (neg h)⟩⟩
  · intro i a eq
    have child : Family bound a := Family.body (eq ▸ selected)
    constructor
    · intro yes x permitted domain
      obtain ⟨w,next,body⟩ := (bind i a eq).1 (pos yes) x permitted domain
      exact ⟨w,next,forces source left right child body⟩
    · intro no
      obtain ⟨x,domain,permitted,w,next,body⟩ := (bind i a eq).2 (neg no)
      exact ⟨x,domain,permitted,w,next,forces source left right child body⟩

theorem body (formed : WF a) (root : Degree (atom 4 i a) r)
    (source : Free.Mask D W b p s) (forced : Free.Forces p s a e P) :
    ∃ u v, Slice p r u ∧ Slice s r v ∧ Free.Mask D W b u v ∧
      Free.Forces u v a e P ∧
      (∀ z, ¬ mark u (atom 4 i a) z) ∧ (∀ z, ¬ mark v (atom 4 i a) z) := by
  obtain ⟨degree,rank⟩ := KeyDegree.total a
  have member : Family r a := ⟨formed,degree,rank,KeyDegree.forallBody formed root rank⟩
  obtain ⟨u,left⟩ := clip p r
  obtain ⟨v,right⟩ := clip s r
  exact ⟨u,v,left,right,mask source left right,forces source left right member forced,
    fun _ => left.rootExcluded root,fun _ => right.rootExcluded root⟩

theorem substitutedBody (formed : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (root : Degree (atom 4 x a) r)
    (source : Free.Mask D W b p s) (forced : Free.Forces p s d e P) :
    ∃ u v, Slice p r u ∧ Slice s r v ∧ Free.Mask D W b u v ∧
      Free.Forces u v d e P ∧
      (∀ z, ¬ mark u (atom 4 x a) z) ∧ (∀ z, ¬ mark v (atom 4 x a) z) := by
  obtain ⟨degree,rank⟩ := KeyDegree.total d
  have member : Family r d := ⟨RawTree.substWF formed sub,degree,rank,
    KeyDegree.substitutedBelow formed safe sub root rank⟩
  obtain ⟨u,left⟩ := clip p r
  obtain ⟨v,right⟩ := clip s r
  exact ⟨u,v,left,right,mask source left right,forces source left right member forced,
    fun _ => left.rootExcluded root,fun _ => right.rootExcluded root⟩


/-- Both binder clauses can use the same lower-degree support at all
assignments and all permitted witnesses. The root mark is absent
from that support at every assignment. -/
theorem lowerBinder (formed : WF a) (root : Degree (atom 4 i a) r)
    (source : Free.Mask D W b p s) :
    ∃ u v, Slice p r u ∧ Slice s r v ∧ Free.Mask D W b u v ∧
      ∀ e,
        (mark p (atom 4 i a) e →
          ∀ x, (lt x b ∨ W i a e x) → D x →
            ∃ z, Choice.Next e i x z ∧ Free.Forces u v a z True) ∧
        (mark s (atom 4 i a) e →
          ∃ x, D x ∧ W i a e x ∧
            ∃ z, Choice.Next e i x z ∧ Free.Forces u v a z False) := by
  obtain ⟨degree,rank⟩ := KeyDegree.total a
  have member : Family r a := ⟨formed,degree,rank,KeyDegree.forallBody formed root rank⟩
  obtain ⟨u,left⟩ := clip p r
  obtain ⟨v,right⟩ := clip s r
  refine ⟨u,v,left,right,mask source left right,?_⟩
  intro e
  constructor
  · intro hit x permitted domain
    obtain ⟨z,next,body⟩ := ((source _ e (.inl hit)).2.2 i a rfl).1 hit x permitted domain
    exact ⟨z,next,forces source left right member body⟩
  · intro hit
    obtain ⟨x,domain,permitted,z,next,body⟩ :=
      ((source _ e (.inr hit)).2.2 i a rfl).2 hit
    exact ⟨x,domain,permitted,z,next,forces source left right member body⟩

#print axioms lowerBinder
#print axioms clip
#print axioms forces
#print axioms mask
#print axioms body
#print axioms substitutedBody
end LTF.RULES.RankSlice
