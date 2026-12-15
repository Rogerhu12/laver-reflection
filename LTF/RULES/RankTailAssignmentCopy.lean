import LTF.RULES.RankTailLocalize
import LTF.RULES.RankTailGen
import LTF.H6.Copy

/-! Transport checked local forcing to a larger code for exactly
the same assignment. The syntax, degree and six checked-table fields
are unchanged. Actual least binder updates avoid the replaced
assignment, so the mask transport preserves every lower-rank row.
The only challenge enlargement is the existing H6.Copy.budget. -/
namespace LTF.RULES.RankTail.AssignmentCopy
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart)
open Tower (names selector)
open Copy (Same Image)
variable {M : Type} [Ops M] [IsPA M]
variable {h v e q p s r t u w a b c d level : M} {P : Prop}

/-- The whole checked prefix is pulled back. Raw logical laws and
the checked self law are independent of the assignment parameter. -/
theorem forces
    (positive : Image v e q p r) (negative : Image v e q s t)
    (step : Copy.Row v e q a u w)
    (forced : LocalForces p s a w P) : LocalForces r t a u P := by
  intro row table
  apply forced row
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro c small
  have lower : Copy.Row v e q c u w := by
    rcases lt_succ.mp small with before | equal
    · exact Copy.smaller step before
    · exact equal.symm ▸ step
  exact ⟨fun yes => (table.1.2 c small).1 ((Copy.copyAt positive lower).mpr yes),
    fun no => (table.1.2 c small).2 ((Copy.copyAt negative lower).mpr no)⟩

/-- Degree filtering commutes exactly with this same-code image. -/
theorem imageSlice
    (image : Image v e q p r)
    (left : RankSlice.Slice p level a) (right : RankSlice.Slice r level b) :
    Image v e q a b := by
  intro c f
  constructor
  · intro hit
    obtain ⟨present,member⟩ := (right c f).mp hit
    rcases (image c f).mp present with ⟨away,old⟩ | ⟨atRoot,small,old⟩
    · exact .inl ⟨away,(left c f).mpr ⟨old,member⟩⟩
    · exact .inr ⟨atRoot,small,(left c v).mpr ⟨old,member⟩⟩
  · intro hit
    rcases hit with ⟨away,old⟩ | ⟨atRoot,small,old⟩
    · obtain ⟨present,member⟩ := (left c f).mp old
      exact (right c f).mpr ⟨(image c f).mpr (.inl ⟨away,present⟩),member⟩
    · obtain ⟨present,member⟩ := (left c v).mp old
      exact (right c f).mpr ⟨(image c f).mpr (.inr ⟨atRoot,small,present⟩),member⟩

theorem tailForces
    (positive : Image v e q p r) (negative : Image v e q s t)
    (step : Copy.Row v e q a u w)
    (forced : TailForces p s level a w P) : TailForces r t level a u P := by
  obtain ⟨oldP,oldS,oldLeft,oldRight,body⟩ := forced
  obtain ⟨newP,newLeft⟩ := RankSlice.clip r level
  obtain ⟨newS,newRight⟩ := RankSlice.clip t level
  exact ⟨newP,newS,newLeft,newRight,
    forces (imageSlice positive oldLeft newLeft)
      (imageSlice negative oldRight newRight) step body⟩

/-- All permitted positive questions at the new code are asked
inside the old, explicit Copy budget. Negative witnesses retain
both the numeric bound and the universal domain permission. -/
theorem mask (smaller : lt v e) (same : Same e v)
    (source : Mask h (Copy.budget e q b) p s)
    (positive : Image v e q p r) (negative : Image v e q s t) :
    Mask h b r t := by
  intro a u hit
  have original : ∃ w, Copy.Row v e q a u w ∧
      (mark p a w ∨ mark s a w) := by
    rcases hit with yes | no
    · obtain ⟨w,step,marked⟩ := Copy.source positive yes
      exact ⟨w,step,.inl marked⟩
    · obtain ⟨w,step,marked⟩ := Copy.source negative no
      exact ⟨w,step,.inr marked⟩
  obtain ⟨w,step,old⟩ := original
  have assignments := Copy.equivalent same step
  have yes := Copy.copyAt positive step
  have no := Copy.copyAt negative step
  obtain ⟨wf,leaf,atoms,bind⟩ := source a w old
  refine ⟨wf,leaf,?_,?_⟩
  · intro i j x y left right
    have originalAtoms := atoms i j x y
      ((assignments i x).mp left) ((assignments j y).mp right)
    constructor
    · intro equal
      exact ⟨fun marked => (originalAtoms.1 equal).1 (yes.mp marked),
        fun marked => (originalAtoms.1 equal).2 (no.mp marked)⟩
    · intro equal
      exact ⟨fun marked => (originalAtoms.2 equal).1 (yes.mp marked),
        fun marked => (originalAtoms.2 equal).2 (no.mp marked)⟩
  · intro i body degree equal rank
    subst a
    constructor
    · intro marked value allowed domain
      obtain ⟨updated,next,forced⟩ :=
        (bind i body degree rfl rank).1 (yes.mp marked)
          value (Copy.ask step allowed) domain
      have child : Copy.Row v e q body updated updated :=
        .inl ⟨Copy.avoid smaller same next,rfl⟩
      exact ⟨updated,Copy.moveNext assignments next,
        tailForces positive negative child forced⟩
    · intro marked
      obtain ⟨value,domain,allowed,updated,next,forced⟩ :=
        (bind i body degree rfl rank).2 (no.mp marked)
      have child : Copy.Row v e q body updated updated :=
        .inl ⟨Copy.avoid smaller same next,rfl⟩
      exact ⟨value,domain,Copy.permit smaller same step allowed,updated,
        Copy.moveNext assignments next,tailForces positive negative child forced⟩

theorem confined
    (closed : RankPersistent.Closed level p s)
    (positive : Image v e q p r) (negative : Image v e q s t) :
    RankPersistent.Closed level r t := by
  intro c f hit
  rcases hit with yes | no
  · obtain ⟨old,_,present⟩ := Copy.source positive yes
    exact closed c old (.inl present)
  · obtain ⟨old,_,present⟩ := Copy.source negative no
    exact closed c old (.inr present)

private theorem imageMono
    (first : Image v e q p r) (second : Image v e q a u)
    (keep : ∀ c f, mark p c f → mark a c f) :
    ∀ c f, mark r c f → mark u c f := by
  intro c f hit
  rcases (first c f).mp hit with ⟨away,present⟩ | ⟨atRoot,small,present⟩
  · exact (second c f).mpr (.inl ⟨away,keep c f present⟩)
  · exact (second c f).mpr (.inr ⟨atRoot,small,keep c v present⟩)

/-- Fixed copied seeds have real extensions at every challenge,
with exactly the same degree bound as the old seeds. -/
theorem ranked
    (smaller : lt v e) (same : Same e v)
    (source : RankedLive h level p s)
    (positive : Image v e q p r) (negative : Image v e q s t) :
    RankedLive h level r t := by
  intro challenge
  obtain ⟨a,d,old,keep,closed⟩ := source (Copy.budget e q challenge)
  obtain ⟨u,newPositive⟩ := Copy.copy v e q a
  obtain ⟨w,newNegative⟩ := Copy.copy v e q d
  exact ⟨u,w,mask smaller same old newPositive newNegative,
    ⟨imageMono positive newPositive keep.1,imageMono negative newNegative keep.2⟩,
    confined closed newPositive newNegative⟩

theorem enlarge
    (smaller : le v e) (same : Same e v)
    (source : RankedLive h level p s)
    (forced : LocalForces p s q v P) :
    ∃ r t, RankedLive h level r t ∧ LocalForces r t q e P := by
  rcases smaller with strict | equal
  · obtain ⟨r,positive⟩ := Copy.copy v e q p
    obtain ⟨t,negative⟩ := Copy.copy v e q s
    have root : Copy.Row v e q q e v := .inr ⟨rfl,rfl,le_refl _⟩
    exact ⟨r,t,ranked strict same source positive negative,
      forces positive negative root forced⟩
  · subst v
    exact ⟨p,s,source,forced⟩

/-- Actual universal elimination into every code for the updated
assignment. The body certificate remains strictly below its parent
degree; no table-family prefix is silently changed. -/
theorem positiveAtChange {i body rootEnv value target degree : M}
    (source : Live h p s) (marked : mark p (atom 4 i body) rootEnv)
    (rank : KeyDegree.Degree (atom 4 i body) degree)
    (domain : names h value) (change : Assignment.Change rootEnv i value target) :
    ∃ u v, RankedLive h degree u v ∧ LocalForces u v body target True := by
  obtain ⟨actual,next⟩ := Choice.nextExists rootEnv i value
  obtain ⟨u,v,lower,bodyForce⟩ := positiveBody source marked rank domain next
  have small : le actual target :=
    le_of_not_lt (fun less => next.2 target less change)
  exact enlarge small (Copy.updates change next.1) lower bodyForce

/-- The original query assignment is a legitimate self-instance.
Its least encoding may be smaller, which the actual copy construction
above handles without identifying their raw environment codes. -/
theorem positiveSelf {i body degree : M}
    (source : Live h p s) (marked : mark p (atom 4 i body) e)
    (rank : KeyDegree.Degree (atom 4 i body) degree)
    (typed : Assignment.Admissible (names h) e) :
    ∃ u v, RankedLive h degree u v ∧ LocalForces u v body e True := by
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup e i
  exact positiveAtChange source marked rank (typed i value lookup)
    ⟨lookup,fun _ _ _ hit => hit⟩

#print axioms mask
#print axioms ranked
#print axioms enlarge
#print axioms positiveAtChange
#print axioms positiveSelf
end LTF.RULES.RankTail.AssignmentCopy
