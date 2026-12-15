import LTF.RULES.RankTailMinimalMask
import LTF.RULES.RankTailReach

/-! A necessary assertion in a minimal mask has an actual retained
universal parent. Its deletion breaks a specific permitted body query,
with a genuine checked countertable at that query. This distinguishes
actual necessity from conservative syntactic dependency closure. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v c e f i body degree x z out : M}
variable {seedP seedS oldP oldS : M} {P : Prop}

def BrokenBody (h b p s u v i body degree e x z : M) :=
  Degree (atom 4 i body) degree ∧ Next e i x z ∧
    ((mark u (atom 4 i body) e ∧
        (lt x b ∨ chart selector i body e x) ∧ names h x ∧
        TailForces p s degree body z True ∧
        ¬ TailForces u v degree body z True) ∨
      (mark v (atom 4 i body) e ∧ names h x ∧
        chart selector i body e x ∧
        TailForces p s degree body z False ∧
        ¬ TailForces u v degree body z False))

/-- All non-binder row conditions survive deletion. Failure therefore
selects an actual retained binder and one of its original witnesses. -/
theorem brokenBody (source : Mask h b p s)
    (included : Free.Includes u v p s) (broken : ¬ Mask h b u v) :
    ∃ i body degree e x z, BrokenBody h b p s u v i body degree e x z := by
  apply Classical.byContradiction
  intro absent
  apply broken
  intro c e hit
  obtain ⟨formed,leaf,atoms,bind⟩ :=
    source c e (hit.imp (included.1 c e) (included.2 c e))
  refine ⟨formed,leaf,?_,?_⟩
  · intro i j x y hx hy
    have old := atoms i j x y hx hy
    exact ⟨fun equal => ⟨fun yes => (old.1 equal).1 (included.1 c e yes),
        fun no => (old.1 equal).2 (included.2 c e no)⟩,
      fun equal => ⟨fun yes => (old.2 equal).1 (included.1 c e yes),
        fun no => (old.2 equal).2 (included.2 c e no)⟩⟩
  · intro i body degree equal rank
    have rootRank : Degree (atom 4 i body) degree := equal ▸ rank
    constructor
    · intro yes x allowed domain
      obtain ⟨z,next,forced⟩ :=
        (bind i body degree equal rank).1 (included.1 c e yes) x allowed domain
      refine ⟨z,next,?_⟩
      apply Classical.byContradiction
      intro missing
      exact absent ⟨i,body,degree,e,x,z,rootRank,next,
        .inl ⟨equal ▸ yes,allowed,domain,forced,missing⟩⟩
    · intro no
      obtain ⟨x,domain,allowed,z,next,forced⟩ :=
        (bind i body degree equal rank).2 (included.2 c e no)
      refine ⟨x,domain,allowed,z,next,?_⟩
      apply Classical.byContradiction
      intro missing
      exact absent ⟨i,body,degree,e,x,z,rootRank,next,
        .inr ⟨equal ▸ no,domain,allowed,forced,missing⟩⟩

def Needed (degree body updated c e : M) :=
  updated = e ∧ lt c (S body) ∧ RankSlice.Family degree c

/-- A deleted point outside this exact body query cannot affect forcing. -/
theorem Erase.positiveReplays (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body f P)
    (outside : ¬ Needed degree body f c e) :
    TailForces out s degree body f P := by
  apply Locality.tailForces forced
  intro d small member
  constructor
  · intro hit
    apply erased.keeps ?_ hit
    intro equal
    obtain ⟨rfl,rfl⟩ := pair_inj equal
    exact outside ⟨rfl,small,member⟩
  · exact fun hit => hit

theorem Erase.negativeReplays (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body f P)
    (outside : ¬ Needed degree body f c e) :
    TailForces p out degree body f P := by
  apply Locality.tailForces forced
  intro d small member
  constructor
  · exact fun hit => hit
  · intro hit
    apply erased.keeps ?_ hit
    intro equal
    obtain ⟨rfl,rfl⟩ := pair_inj equal
    exact outside ⟨rfl,small,member⟩

theorem Erase.positiveNeeded (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body f P)
    (missing : ¬ TailForces out s degree body f P) :
    Needed degree body f c e := by
  apply Classical.byContradiction
  exact fun outside => missing (erased.positiveReplays forced outside)

theorem Erase.negativeNeeded (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body f P)
    (missing : ¬ TailForces p out degree body f P) :
    Needed degree body f c e := by
  apply Classical.byContradiction
  exact fun outside => missing (erased.negativeReplays forced outside)

/-- Failure gives an actual finite checked table on the exact new
strict slices, not merely the absence of a chosen certificate. -/
theorem countertable (missing : ¬ TailForces u v degree body f P) :
    ∃ a d table, RankSlice.Slice u degree a ∧ RankSlice.Slice v degree d ∧
      CheckedTables.Family a d f (S body) table ∧ ¬ (bit table body ↔ P) := by
  obtain ⟨a,left⟩ := RankSlice.clip u degree
  obtain ⟨d,right⟩ := RankSlice.clip v degree
  have failure : ¬ LocalForces a d body f P :=
    fun forced => missing ⟨a,d,left,right,forced⟩
  apply Classical.byContradiction
  intro absent
  apply failure
  intro table actual
  apply Classical.byContradiction
  exact fun bad => absent ⟨a,d,table,left,right,actual,bad⟩

theorem BrokenBody.counter
    (broken : BrokenBody h b p s u v i body degree e x z) :
    ∃ a d table, RankSlice.Slice u degree a ∧ RankSlice.Slice v degree d ∧
      CheckedTables.Family a d z (S body) table ∧
      ((mark u (atom 4 i body) e ∧ ¬ bit table body) ∨
        (mark v (atom 4 i body) e ∧ bit table body)) := by
  rcases broken.2.2 with positive | negative
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable positive.2.2.2.2
    have no : ¬ bit table body :=
      fun hit => bad ⟨fun _ => True.intro,fun _ => hit⟩
    exact ⟨a,d,table,left,right,actual,.inl ⟨positive.1,no⟩⟩
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable negative.2.2.2.2
    have yes : bit table body := by
      apply Classical.byContradiction
      exact fun no => bad ⟨no,False.elim⟩
    exact ⟨a,d,table,left,right,actual,.inr ⟨negative.1,yes⟩⟩

/-- This is a real dependency edge in the unchanged original Mask. -/
theorem BrokenBody.edge
    (broken : BrokenBody h b p s u v i body degree f x z)
    (included : Free.Includes u v p s)
    (needed : Needed degree body z c e)
    (marked : mark p c e ∨ mark s c e) :
    Dependency.Edge h b p s (pair (atom 4 i body) f) (pair c e) := by
  refine ⟨i,body,degree,f,x,e,c,rfl,rfl,broken.1,?_,?_,
    marked,needed.2.2,needed.2.1⟩
  · rcases broken.2.2 with positive | negative
    · exact ⟨positive.2.2.1,
        .inl ⟨included.1 _ _ positive.1,positive.2.1⟩⟩
    · exact ⟨negative.2.1,
        .inr ⟨included.2 _ _ negative.1,negative.2.2.1⟩⟩
  · exact needed.1 ▸ broken.2.1

/-- A positive assertion outside the seed is essential at a concrete
retained parent, with the original allowed value and update. -/
theorem Minimal.positiveParent
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (present : mark p c e) (notSeed : ¬ mark seedP c e) :
    ∃ out i body degree f x z,
      Erase p (pair c e) out ∧
      BrokenBody h b p s out s i body degree f x z ∧
      Needed degree body z c e := by
  obtain ⟨out,erased⟩ := erase p (pair c e)
  have included : Free.Includes out s p s :=
    ⟨fun _ _ hit => erased.forget _ hit,fun _ _ hit => hit⟩
  obtain ⟨i,body,degree,f,x,z,broken⟩ :=
    brokenBody minimal.mask included (minimal.positiveEssential present notSeed erased)
  have needed : Needed degree body z c e := by
    rcases broken.2.2 with positive | negative
    · exact erased.positiveNeeded positive.2.2.2.1 positive.2.2.2.2
    · exact erased.positiveNeeded negative.2.2.2.1 negative.2.2.2.2
  exact ⟨out,i,body,degree,f,x,z,erased,broken,needed⟩

theorem Minimal.negativeParent
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (present : mark s c e) (notSeed : ¬ mark seedS c e) :
    ∃ out i body degree f x z,
      Erase s (pair c e) out ∧
      BrokenBody h b p s p out i body degree f x z ∧
      Needed degree body z c e := by
  obtain ⟨out,erased⟩ := erase s (pair c e)
  have included : Free.Includes p out p s :=
    ⟨fun _ _ hit => hit,fun _ _ hit => erased.forget _ hit⟩
  obtain ⟨i,body,degree,f,x,z,broken⟩ :=
    brokenBody minimal.mask included (minimal.negativeEssential present notSeed erased)
  have needed : Needed degree body z c e := by
    rcases broken.2.2 with positive | negative
    · exact erased.negativeNeeded positive.2.2.2.1 positive.2.2.2.2
    · exact erased.negativeNeeded negative.2.2.2.1 negative.2.2.2.2
  exact ⟨out,i,body,degree,f,x,z,erased,broken,needed⟩

#print axioms brokenBody
#print axioms countertable
#print axioms BrokenBody.counter
#print axioms BrokenBody.edge
#print axioms Minimal.positiveParent
#print axioms Minimal.negativeParent
end LTF.RULES.RankTail.MinimalMask
