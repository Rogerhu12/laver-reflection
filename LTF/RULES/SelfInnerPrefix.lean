import LTF.RULES.SelfInnerMerge

/-! Restrict all rows to a formula-code prefix. Binder bodies have
smaller codes, so their forcing is preserved. This permits insertion
of a new positive or negative universal without a coherence premise. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Choices Next)
open Free (Includes)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choices M}
variable {p s r d b c e cut i y x v : M} {P : Prop}

def Prefix (p cut r : M) :=
  ∀ c e, mark r c e ↔ lt c cut ∧ mark p c e

theorem prune (p cut : M) : ∃ r, Prefix p cut r := by
  let Q := fun z : M => ∃ c e, z = pair c e ∧ lt c cut ∧ mark p c e
  have dp : Definable Q := by
    unfold Q mark bit pair S
    definable
  obtain ⟨r,spec,_⟩ := Names.code_of dp p (by
    rintro z ⟨c,e,rfl,_,hit⟩
    exact Names.bit_lt hit)
  refine ⟨r,?_⟩
  intro c e
  change bit r (pair c e) ↔ _
  rw [spec]
  constructor
  · rintro ⟨a,v,eq,small,hit⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨small,hit⟩
  · rintro ⟨small,hit⟩
    exact ⟨c,e,rfl,small,hit⟩

theorem Prefix.excludes (part : Prefix p cut r) (high : le cut c) :
    ¬ mark r c e :=
  fun hit => not_lt_of_le high ((part c e).mp hit).1

theorem pruneForces (positive : Prefix p cut r) (negative : Prefix s cut d)
    (room : lt c cut) (forced : Forces p s c e P) : Forces r d c e P := by
  intro t table
  apply forced t
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro q small
  have inside := lt_of_le_of_lt (lt_succ.mp small) room
  exact ⟨fun hit => (table.1.2 q small).1 ((positive q e).mpr ⟨inside,hit⟩),
    fun hit => (table.1.2 q small).2 ((negative q e).mpr ⟨inside,hit⟩)⟩

theorem pruneMask (mask : Mask D W b p s)
    (positive : Prefix p cut r) (negative : Prefix s cut d) : Mask D W b r d := by
  intro c e hit
  have room : lt c cut :=
    hit.elim (fun h => ((positive c e).mp h).1) (fun h => ((negative c e).mp h).1)
  have left : mark r c e → mark p c e := fun h => ((positive c e).mp h).2
  have right : mark d c e → mark s c e := fun h => ((negative c e).mp h).2
  obtain ⟨leaf,atoms,bind⟩ := mask c e (hit.imp left right)
  refine ⟨leaf,?_,?_⟩
  · intro i j x z hx hz
    have old := atoms i j x z hx hz
    exact ⟨fun eq => ⟨fun h => (old.1 eq).1 (left h),
      fun h => (old.1 eq).2 (right h)⟩,
      fun eq => ⟨fun h => (old.2 eq).1 (left h),
      fun h => (old.2 eq).2 (right h)⟩⟩
  · intro i y eq
    have bodyRoom : lt y cut := lt_trans (Choice.rightSmall 4 i y) (eq ▸ room)
    constructor
    · intro yes x can domain
      obtain ⟨v,next,body⟩ := (bind i y eq).1 (left yes) x can domain
      exact ⟨v,next,pruneForces positive negative bodyRoom body⟩
    · intro no
      obtain ⟨x,domain,can,v,next,body⟩ := (bind i y eq).2 (right no)
      exact ⟨x,domain,can,v,next,pruneForces positive negative bodyRoom body⟩

theorem addBinder (mask : Mask D W b p s)
    (answers : ∀ x, (lt x b ∨ W i y e x) → D x →
      ∃ v, Next e i x v ∧ Forces p s y v True) :
    ∃ r d, Mask D W b r d ∧ Forces r d (atom 4 i y) e True := by
  obtain ⟨r,positive⟩ := prune p (S y)
  obtain ⟨d,negative⟩ := prune s (S y)
  have new := pruneMask mask positive negative
  have no : ¬ mark d (atom 4 i y) e :=
    negative.excludes (succ_le_of_lt (Choice.rightSmall 4 i y))
  have fresh : ∀ t, Includes r d t d → Row D W b t d (atom 4 i y) e := by
    intro t keep
    apply allRow
    · intro _ x can domain
      obtain ⟨v,next,body⟩ := answers x can domain
      exact ⟨v,next,(pruneForces positive negative (lt_succ_self y) body).mono keep⟩
    · exact fun hit => (no hit).elim
  obtain ⟨t,full,marked⟩ := appendPos new fresh
  exact ⟨t,d,full,byPositive marked⟩

theorem negativeAll (domain : D x) (can : W i y e x)
    (next : Next e i x v) (negativeBody : Negative D W y v) :
    Negative D W (atom 4 i y) e := by
  intro b
  obtain ⟨p,s,source,body⟩ := negativeBody b
  obtain ⟨r,positive⟩ := prune p (S y)
  obtain ⟨d,negative⟩ := prune s (S y)
  have new := pruneMask source positive negative
  have no : ¬ mark r (atom 4 i y) e :=
    positive.excludes (succ_le_of_lt (Choice.rightSmall 4 i y))
  have fresh : ∀ t, Includes r d r t → Row D W b r t (atom 4 i y) e := by
    intro t keep
    apply allRow
    · exact fun hit => (no hit).elim
    · exact fun _ => ⟨x,domain,can,v,next,
        (pruneForces positive negative (lt_succ_self y) body).mono keep⟩
  obtain ⟨t,full,marked⟩ := appendNeg new fresh
  exact ⟨r,t,full,byNegative marked⟩

#print axioms pruneForces
#print axioms pruneMask
#print axioms addBinder
#print axioms negativeAll
end LTF.RULES.SelfInner
