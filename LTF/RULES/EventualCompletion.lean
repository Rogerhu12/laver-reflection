import LTF.RULES.LiveSlice
import LTF.RULES.DistCode

/-! A common completion for every persistent source gives a uniform
source challenge for an entire definable table constraint. The proof
projects source signs to one bounded prefix and uses PA finite
persistence. It never infers a sign from an arbitrary false table bit. -/
namespace LTF.RULES.EventualCompletion
open Laver.Arith
open LTF.A.Model LTF.H6
open Tower (names)
open Choice (chart)
open Stable (Live Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {Q : M → Prop} {w : Form 4} {h cut e p s a d b k z : M}

def Bad (Q : M → Prop) (cut e p s : M) :=
  ∀ t, Free.Compatible p s cut e t → ¬ Q t

theorem badDefined (dq : Definable Q) (cut e : M) :
    Definable₂ (Bad Q cut e) := by
  unfold Definable₂ Bad Free.Compatible Free.Laws Choice.negCode Diagonal.atom
  repeat' first
    | apply app₁ dq
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem sliceBad (left : Slice p cut e a) (right : Slice s cut e d)
    (bad : Bad Q cut e p s) : Bad Q cut e a d := by
  intro t table
  apply bad t
  refine ⟨table.1,?_⟩
  intro c small
  exact ⟨fun hit => (table.2 c small).1 ((left c e).mpr ⟨rfl,small,hit⟩),
    fun hit => (table.2 c small).2 ((right c e).mpr ⟨rfl,small,hit⟩)⟩

def Stage (w : Form 4) (Q : M → Prop) (h cut e z b : M) :=
  ∃ p s, z = pair p s ∧ Bad Q cut e p s ∧
    ∃ u v, Free.Mask (names h) (chart w) b u v ∧ Free.Includes p s u v

theorem stageDefined (dq : Definable Q) (w : Form 4) (h cut e : M) :
    Definable₂ (Stage w Q h cut e) := by
  unfold Definable₂ Stage Free.Includes
  repeat' first
    | apply app₂ (badDefined dq cut e)
    | apply DistCode.maskDef w
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Stage.lower (larger : le k b) (source : Stage w Q h cut e z b) :
    Stage w Q h cut e z k := by
  obtain ⟨p,s,equal,bad,u,v,mask,keep⟩ := source
  exact ⟨p,s,equal,bad,u,v,Free.weakenBound mask larger,keep⟩

/-- The same internally bounded pair of source slices occurs at
every challenge. It therefore is an actual persistent support. -/
theorem extractBad (dq : Definable Q)
    (every : ∀ b, ∃ p s, Free.Mask (names h) (chart w) b p s ∧ Bad Q cut e p s) :
    ∃ p s, Live (names h) (chart w) p s ∧ Bad Q cut e p s := by
  let limit := Stable.sliceLimit cut e
  have finite (b : M) : ∃ z, lt z (pair limit limit) ∧ Stage w Q h cut e z b := by
    obtain ⟨p,s,mask,bad⟩ := every b
    obtain ⟨a,smallA,left⟩ := Stable.slice p cut e
    obtain ⟨d,smallD,right⟩ := Stable.slice s cut e
    exact ⟨pair a d,pair_lt_pair smallA smallD,a,d,rfl,
      sliceBad left right bad,p,s,mask,Stable.slicesInclude left right⟩
  obtain ⟨z,_,persistent⟩ := Choice.persistent (stageDefined dq w h cut e)
    (fun _ _ _ larger source => Stage.lower larger source) (pair limit limit) finite
  obtain ⟨p,s,equal,bad,_⟩ := persistent (num 0)
  refine ⟨p,s,?_,bad⟩
  intro b
  obtain ⟨u,v,new,_,a,d,mask,keep⟩ := persistent b
  obtain ⟨left,right⟩ := pair_inj (equal.symm.trans new)
  subst u v
  exact ⟨a,d,mask,keep⟩

theorem eventually (dq : Definable Q)
    (complete : ∀ p s, Live (names h) (chart w) p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t) :
    ∃ b, ∀ p s, Free.Mask (names h) (chart w) b p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t := by
  apply Classical.byContradiction
  intro none
  have every (b : M) : ∃ p s, Free.Mask (names h) (chart w) b p s ∧ Bad Q cut e p s := by
    apply Classical.byContradiction
    intro absent
    apply none
    refine ⟨b,?_⟩
    intro p s mask
    apply Classical.byContradiction
    intro noTable
    exact absent ⟨p,s,mask,fun t table yes => noTable ⟨t,table,yes⟩⟩
  obtain ⟨p,s,live,bad⟩ := extractBad dq every
  obtain ⟨t,table,yes⟩ := complete p s live
  exact bad t table yes

theorem criterion (dq : Definable Q) :
    (∀ p s, Live (names h) (chart w) p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t) ↔
    (∃ b, ∀ p s, Free.Mask (names h) (chart w) b p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t) := by
  constructor
  · exact eventually dq
  · rintro ⟨b,completion⟩ p s live
    obtain ⟨u,v,mask,keep⟩ := live b
    obtain ⟨t,table,yes⟩ := completion u v mask
    exact ⟨t,table.pull keep,yes⟩

theorem eventuallyAbove (dq : Definable Q)
    (complete : ∀ p s, Live (names h) (chart w) p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names h) (chart w) b p s →
      ∃ t, Free.Compatible p s cut e t ∧ Q t := by
  obtain ⟨bound,good⟩ := eventually dq complete
  exact ⟨bound,fun _ higher p s mask =>
    good p s (Free.weakenBound mask higher)⟩

#print axioms extractBad
#print axioms eventually
#print axioms criterion
#print axioms eventuallyAbove
end LTF.RULES.EventualCompletion
