import LTF.RULES.RankTailEssentialKeys
import LTF.RULES.RankTailRelativeResponse
import LTF.RULES.RankTailFiniteResponses

/-! Cofinal actual parents at one fixed child assignment.
The source predicate retains the original table and the very same
mask codes. Finite persistence selects only the parent formula and
its sign. No bound on the parent's original assignment is used. -/
namespace LTF.RULES.RankTail.ParentResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {Q : M → M → M → M → Prop}
variable {h r tag head childEnv cut table smaller : M}
variable {p s u v i body degree sourceEnv value updated : M}
variable {k old syntaxBound : M}

/-- Two updates of the same slot forget its previous value.
The least representative is therefore the same actual PA code. -/
theorem overwriteChange {e f x y z : M}
    (first : Assignment.Change e i x f) :
    Assignment.Change f i y z ↔ Assignment.Change e i y z := by
  constructor
  · intro step
    exact ⟨step.1,fun j different a oldValue =>
      step.2 j different a (first.2 j different a oldValue)⟩
  · intro step
    refine ⟨step.1,?_⟩
    intro j different a newValue
    obtain ⟨b,oldValue⟩ := Diagonal.existsLookup e j
    have same : b = a :=
      Diagonal.unique (first.2 j different b oldValue) newValue
    exact same ▸ step.2 j different b oldValue

theorem overwriteNext {e f x y z : M}
    (first : Assignment.Change e i x f) (second : Next f i y z) :
    Next e i y z :=
  ⟨(overwriteChange first).mp second.1,
    fun a small changed => second.2 a small ((overwriteChange first).mpr changed)⟩

/-- Read an actual strict-tail response in the original common table.
Only the concrete parent degree bound is needed. -/
theorem tailAt {P : Prop}
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (actual : GlobalFiniteTable h u v cut table)
    (room : le degree r)
    (admitted : Assignment.Admissible (names h) updated)
    (small : lt (pair body updated) cut)
    (forced : TailForces p s degree body updated P) :
    (mark table body updated ↔ P) := by
  obtain ⟨a,positive⟩ := RankSlice.clip p degree
  obtain ⟨d,negative⟩ := RankSlice.clip s degree
  have lower : GlobalFiniteTable h a d cut table :=
    actual.pull ⟨positive.mono left room,negative.mono right room⟩
  exact lower.forces admitted small (forced.onSlice positive negative)

/-- Q records all original protected data, including any minimality,
failure graph, support projection, and history. It is evaluated on
the same source masks used for the actual row response. -/
def At (Q : M → M → M → M → Prop)
    (h r tag head childEnv cut table : M) :=
  ∃ p s u v i body degree sourceEnv value,
    Q cut table p s ∧
    head = atom 4 i body ∧
    Mask h cut p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v cut table ∧
    Degree head degree ∧ le degree r ∧
    Next sourceEnv i value childEnv ∧
    ((tag = num 0 ∧ mark p head sourceEnv) ∨
      (tag = num 1 ∧ mark s head sourceEnv ∧ names h value ∧
        Choice.chart selector i body sourceEnv value ∧
        TailForces p s degree body childEnv False))

theorem atDefined (defined : Definable₄ Q) (h r childEnv : M) :
    Definable₄ (fun tag head cut table =>
      At Q h r tag head childEnv cut table) := by
  unfold Definable₄ At le Diagonal.atom
  repeat' first
    | apply app₄ defined
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply app₂ KeyDegree.defined
    | apply nextDef
    | apply tailFalseDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem At.original (present : At Q h r tag head childEnv cut table) :
    ∃ p s, Q cut table p s := by
  obtain ⟨p,s,_,_,_,_,_,_,_,source,_⟩ := present
  exact ⟨p,s,source⟩

theorem At.polarity (present : At Q h r tag head childEnv cut table) :
    tag = num 0 ∨ tag = num 1 := by
  obtain ⟨p,s,u,v,i,body,degree,e,x,_,_,_,_,_,_,_,_,_,signed⟩ := present
  exact signed.elim (fun yes => .inl yes.1) (fun no => .inr no.1)

theorem At.shape (present : At Q h r tag head childEnv cut table) :
    ∃ i body degree, head = atom 4 i body ∧
      LTF.LA2.Checker.WF body ∧ Degree head degree ∧ le degree r := by
  obtain ⟨p,s,u,v,i,body,degree,e,x,source,equal,mask,left,right,
    actual,rank,room,next,signed⟩ := present
  have hit : mark p head e ∨ mark s head e :=
    signed.elim (fun yes => .inl yes.2) (fun no => .inr no.2.1)
  have formed := mask.formed hit
  rw [equal] at formed
  exact ⟨i,body,degree,equal,NormImages.wfAll formed,rank,room⟩

theorem At.lower
    (closed : ∀ p s, ExtendibleTables.Closed (fun cut table => Q cut table p s))
    (present : At Q h r tag head childEnv cut table) (small : le smaller cut) :
    At Q h r tag head childEnv smaller table := by
  obtain ⟨p,s,u,v,i,body,degree,e,x,source,equal,mask,left,right,
    actual,rank,room,next,signed⟩ := present
  exact ⟨p,s,u,v,i,body,degree,e,x,closed p s small source,equal,
    weakenBound mask small,left,right,actual.restrict small,rank,room,next,signed⟩

theorem atClosed
    (closed : ∀ p s, ExtendibleTables.Closed (fun cut table => Q cut table p s)) :
    ExtendibleTables.Closed (At Q h r tag head childEnv) :=
  fun small present => present.lower closed small

private theorem headInjective {j a : M} (equal : atom 4 i body = atom 4 j a) :
    i = j ∧ body = a := by
  have parts := pair_inj (pair_inj equal).2
  exact ⟨parts.1,(pair_inj parts.2).1⟩

/-- The source assignment may change with every later response.
Its already-updated child assignment fixes all subsequent updates
of this binder exactly, not merely up to the value key. -/
theorem At.positive
    (present : At Q h r (num 0) (atom 4 i body) childEnv cut table)
    (admitted : Assignment.Admissible (names h) childEnv)
    (domain : names h value) (next : Next childEnv i value updated)
    (allowed : lt value cut) (small : lt (pair body updated) cut) :
    mark table body updated := by
  obtain ⟨p,s,u,v,j,a,degree,e,x,source,equal,mask,left,right,
    actual,rank,room,first,signed⟩ := present
  have indices := headInjective equal
  have binder : j = i := indices.1.symm
  have subformula : a = body := indices.2.symm
  subst j
  subst a
  have marked : mark p (atom 4 i body) e := by
    rcases signed with yes | no
    · exact yes.2
    · exact ((show (0 : Nat) ≠ 1 by decide) (num_inj.mp no.1)).elim
  have sourceNext := overwriteNext first.1 next
  obtain ⟨z,selected,forced⟩ :=
    ((mask (atom 4 i body) e (.inl marked)).2.2.2
      i body degree rfl rank).1 marked value (.inl allowed) domain
  have same : z = updated := Choice.nextUnique selected sourceNext
  subst z
  exact (tailAt left right actual room
    (Assignment.preserves admitted domain next.1) small forced).mpr trivial

theorem positiveResponds
    (admitted : Assignment.Admissible (names h) childEnv) :
    RelativeResponses.Responds
      (At Q h r (num 0) (atom 4 i body) childEnv) h k old i body childEnv := by
  intro value updated domain next
  let point := pair body updated
  refine ⟨S (add value point),?_⟩
  intro cut table large present history
  have allowed : lt value cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right value point) (lt_succ_self _)) large
  have small : lt (pair body updated) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_left value point) (lt_succ_self _)) large
  exact present.positive admitted domain next allowed small

/-- This negative branch uses the actual chosen negative row response.
It does not infer a negative marker from a false universal bit. -/
theorem At.negative
    (present : At Q h r (num 1) (atom 4 i body) childEnv cut table)
    (admitted : Assignment.Admissible (names h) childEnv)
    (small : lt (pair body childEnv) cut) :
    ¬ mark table body childEnv := by
  obtain ⟨p,s,u,v,j,a,degree,e,x,source,equal,mask,left,right,
    actual,rank,room,next,signed⟩ := present
  have indices := headInjective equal
  have binder : j = i := indices.1.symm
  have subformula : a = body := indices.2.symm
  subst j
  subst a
  have forced : TailForces p s degree body childEnv False := by
    rcases signed with yes | no
    · exact ((show (1 : Nat) ≠ 0 by decide) (num_inj.mp yes.1)).elim
    · exact no.2.2.2.2
  exact (tailAt left right actual room admitted small forced).mp

theorem negativeEventually
    (admitted : Assignment.Admissible (names h) childEnv) :
    ∃ bound, ∀ cut table, le bound cut →
      At Q h r (num 1) (atom 4 i body) childEnv cut table →
      ¬ mark table body childEnv :=
  ⟨S (pair body childEnv),fun cut table large present =>
    present.negative admitted (lt_of_lt_of_le (lt_succ_self _) large)⟩

/-- Exact conversion from a deletion failure. All original masks and
the original common table are retained. The separate checked
countertable is not used as a mask. The failure itself is not asserted
to survive weakening of the requested challenge. -/
theorem fromBroken {actualCut outP outS x z c : M}
    (source : Q cut table p s) (mask : Mask h actualCut p s)
    (large : le cut actualCut)
    (included : Free.Includes outP outS p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (actual : GlobalFiniteTable h u v cut table)
    (broken : MinimalMask.BrokenBody h actualCut p s outP outS
      i body degree sourceEnv x z)
    (needed : MinimalMask.Needed degree body z c childEnv)
    (room : le degree r) :
    ∃ tag, At Q h r tag (atom 4 i body) childEnv cut table := by
  have next : Next sourceEnv i x childEnv := needed.1 ▸ broken.2.1
  rcases broken.2.2 with yes | no
  · exact ⟨num 0,p,s,u,v,i,body,degree,sourceEnv,x,source,rfl,
      weakenBound mask large,left,right,actual,broken.1,room,next,
      .inl ⟨rfl,included.1 _ _ yes.1⟩⟩
  · have forced : TailForces p s degree body childEnv False :=
      needed.1 ▸ no.2.2.2.1
    exact ⟨num 1,p,s,u,v,i,body,degree,sourceEnv,x,source,rfl,
      weakenBound mask large,left,right,actual,broken.1,room,next,
      .inr ⟨rfl,included.2 _ _ no.1,no.2.1,no.2.2.1,forced⟩⟩

private def Stage (Q : M → M → M → M → Prop)
    (h r childEnv syntaxBound k old record cut : M) :=
  ∃ tag head table, record = pair tag head ∧ lt head syntaxBound ∧
    At Q h r tag head childEnv cut table ∧ ExtendibleTables.Prefix k old table

private theorem stageDefined (defined : Definable₄ Q)
    (h r childEnv syntaxBound k old : M) :
    Definable₂ (Stage Q h r childEnv syntaxBound k old) := by
  unfold Definable₂ Stage
  repeat' first
    | apply app₄ (atDefined defined h r childEnv)
    | apply app₂ (ExtendibleTables.prefixDefined k)
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

/-- Finite persistence fixes a real signed parent formula while all
unbounded source assignments, actual masks and tables may vary.
The original prefix is preserved literally throughout. -/
theorem stabilize (defined : Definable₄ Q)
    (closed : ∀ p s, ExtendibleTables.Closed (fun cut table => Q cut table p s))
    (cofinal : ∀ requested, ∃ cut table tag head,
      le requested cut ∧ lt head syntaxBound ∧
      At Q h r tag head childEnv cut table ∧
      ExtendibleTables.Prefix k old table) :
    ∃ tag head, lt head syntaxBound ∧
      (tag = num 0 ∨ tag = num 1) ∧
      (∃ i body degree, head = atom 4 i body ∧
        LTF.LA2.Checker.WF body ∧ Degree head degree ∧ le degree r) ∧
      ExtendibleTables.Extendible (At Q h r tag head childEnv) k old := by
  let limit := pair (num 2) syntaxBound
  have oneSmall : lt (num 1 : M) (num 2) := by
    rw [numeral 1]
    exact lt_succ_self _
  have every (requested : M) :
      ∃ record, lt record limit ∧
        Stage Q h r childEnv syntaxBound k old record requested := by
    obtain ⟨cut,table,tag,head,large,small,present,history⟩ := cofinal requested
    have tagSmall : lt tag (num 2) := by
      rcases present.polarity with zero | one
      · rw [zero]
        exact lt_trans zero_lt_one oneSmall
      · rw [one]
        exact oneSmall
    exact ⟨pair tag head,pair_lt_pair tagSmall small,tag,head,table,rfl,
      small,present.lower closed large,history⟩
  have lower : ∀ record cut smaller, le smaller cut →
      Stage Q h r childEnv syntaxBound k old record cut →
      Stage Q h r childEnv syntaxBound k old record smaller := by
    rintro record cut smaller small ⟨tag,head,table,equal,bounded,present,history⟩
    exact ⟨tag,head,table,equal,bounded,present.lower closed small,history⟩
  obtain ⟨record,bounded,persistent⟩ :=
    Choice.persistent (stageDefined defined h r childEnv syntaxBound k old)
      lower limit every
  obtain ⟨tag,head,table,first,small,present,history⟩ := persistent (num 0)
  refine ⟨tag,head,small,present.polarity,present.shape,?_⟩
  intro cut above
  obtain ⟨newTag,newHead,newTable,second,_,current,matching⟩ := persistent cut
  have same := pair_inj (first.symm.trans second)
  have tagEqual : newTag = tag := same.1.symm
  have headEqual : newHead = head := same.2.symm
  subst newTag
  subst newHead
  exact ⟨newTable,current,matching⟩

/-- Forgetting the selected parent keeps the exact original source
relation, table and prefix. Thus no original priority condition is
lost when passing to this persistent subfamily. -/
theorem originalStable
    (stable : ExtendibleTables.Extendible (At Q h r tag head childEnv) k old) :
    ExtendibleTables.Extendible (fun cut table => ∃ p s, Q cut table p s) k old :=
  stable.map (fun _ _ present => present.original)


/-- The selected branch has a real continuation at every requested
cut. In its positive case all actual domain values are answered at
the fixed child assignment; in its negative case the original
negative witness remains false on every sufficiently large table. -/
theorem select (defined : Definable₄ Q)
    (closed : ∀ p s, ExtendibleTables.Closed (fun cut table => Q cut table p s))
    (admitted : Assignment.Admissible (names h) childEnv)
    (cofinal : ∀ requested, ∃ cut table tag head,
      le requested cut ∧ lt head syntaxBound ∧
      At Q h r tag head childEnv cut table ∧
      ExtendibleTables.Prefix k old table) :
    ∃ i body degree, lt (atom 4 i body) syntaxBound ∧
      LTF.LA2.Checker.WF body ∧ Degree (atom 4 i body) degree ∧ le degree r ∧
      ExtendibleTables.Extendible (fun cut table => ∃ p s, Q cut table p s) k old ∧
      ((ExtendibleTables.Extendible
          (At Q h r (num 0) (atom 4 i body) childEnv) k old ∧
        RelativeResponses.Responds
          (At Q h r (num 0) (atom 4 i body) childEnv) h k old i body childEnv) ∨
       (ExtendibleTables.Extendible
          (At Q h r (num 1) (atom 4 i body) childEnv) k old ∧
        ∃ bound, ∀ cut table, le bound cut →
          At Q h r (num 1) (atom 4 i body) childEnv cut table →
          ¬ mark table body childEnv)) := by
  obtain ⟨tag,head,small,polarity,shape,stable⟩ := stabilize defined closed cofinal
  obtain ⟨i,body,degree,equal,formed,rank,room⟩ := shape
  subst head
  refine ⟨i,body,degree,small,formed,rank,room,originalStable stable,?_⟩
  rcases polarity with zero | one
  · subst tag
    exact .inl ⟨stable,positiveResponds admitted⟩
  · subst tag
    exact .inr ⟨stable,negativeEventually admitted⟩

#print axioms overwriteNext
#print axioms tailAt
#print axioms fromBroken
#print axioms stabilize
#print axioms positiveResponds
#print axioms negativeEventually
#print axioms originalStable
#print axioms select
end LTF.RULES.RankTail.ParentResponses
