import LTF.RULES.RankTailTruncatedJoint
import LTF.RULES.RankTailTableCode
import LTF.RULES.RankTailJoint

/-! A rank bound on the positive seed suffices for the truncation
step. Negative universals above that bound are read false directly.
The construction starts from one actual lower-support table and
does not place a rank bound on the whole negative seed. -/
namespace LTF.RULES.RankTail.NegativeLift
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s v r cut old code : M}

/-- Encoding the same real table transports its actual checked raw
rows. The only queried formulas are within the original point cut. -/
theorem encodedLaws
    (table : GlobalFiniteTable h p v cut old)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (Truncate.Read (Coded.Terminal code) c e ↔ mark old c e)) :
    Truncate.LowAt (Coded.Terminal code) h r cut := by
  intro c e admitted point
  obtain ⟨row,actual,matching⟩ := table.1 c e admitted point
  refine ⟨?_,?_,?_⟩
  · intro x y a d degree small wf safe sub _ _
    have formed : WF (KeyTruth.instCode x a d) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro x wf) (RawTree.substWF wf sub)
    have query := MultiArchiveMax.pointSmall (lt_succ.mp small) point
    exact (reading _ e formed admitted query).mpr
      ((matching _ small).mp (actual.2.1 x y a d small wf safe sub))
  · intro i a b degree wa wb fresh small _ _
    have formed : WF (DistGeneral.code i a b) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb))
        (RawTree.wfImpIntro wa (RawTree.wfAllIntro i wb))
    have query := MultiArchiveMax.pointSmall (lt_succ.mp small) point
    exact (reading _ e formed admitted query).mpr
      ((matching _ small).mp (actual.2.2.1 i a b wa wb fresh small))
  · intro i a degree wf small _ _ yes
    have headPoint := MultiArchiveMax.pointSmall (lt_succ.mp small) point
    have headTrue := (reading _ e (RawTree.wfAllIntro i wf) admitted headPoint).mp yes
    have bodySmall := lt_trans (Choice.rightSmall 4 i a) small
    have bodyPoint := MultiArchiveMax.pointSmall (lt_succ.mp bodySmall) point
    have bodyTrue := actual.2.2.2.2.1 i a wf small ((matching _ small).mpr headTrue)
    exact (reading a e wf admitted bodyPoint).mpr ((matching a bodySmall).mp bodyTrue)

/-- Strict truncation of an actual coded table, with full readback
of the truncated predicate and of every lower Boolean hull. -/
theorem truncateTable
    (table : GlobalFiniteTable h p v cut old)
    (atoms : Coded.TableAtoms h cut old) :
    ∃ code fresh, GlobalFiniteTable h (num 0) (num 0) cut fresh ∧
      Coded.TableAtoms h cut fresh ∧
      (∀ c e, lt (pair c e) cut →
        (mark fresh c e ↔
          Truncate.Read (Truncate.Terminal (Coded.Terminal code) r) c e)) ∧
      (∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
        (Truncate.Read (Coded.Terminal code) c e ↔ mark old c e)) ∧
      ∀ c e, Assignment.Admissible (names h) e →
        lt (pair c e) cut → RankBoolean.Hull r c →
        (mark fresh c e ↔ mark old c e) := by
  obtain ⟨keyBound,code,_,reading⟩ := Coded.encodeTable table atoms
  have empty (c e : M) : ¬ mark (num 0) c e :=
    fun hit => not_lt_zero _ (Names.bit_lt hit)
  have closed : RankPersistent.Closed r (num 0) (num 0) :=
    fun c e hit => (hit.elim (empty c e) (empty c e)).elim
  have signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (mark (num 0) c e → Truncate.Read (Coded.Terminal code) c e) ∧
      (mark (num 0) c e → ¬ Truncate.Read (Coded.Terminal code) c e) :=
    fun c e _ _ => ⟨fun hit => (empty c e hit).elim,
      fun hit => (empty c e hit).elim⟩
  obtain ⟨fresh,logical,matching,preserved⟩ :=
    Truncate.jointFromLow (Coded.terminalDefined code) (Coded.atomicAt code)
      (encodedLaws table reading) closed signs
  have newAtoms : Coded.TableAtoms h cut fresh := by
    intro i j e x y admitted left right
    constructor
    · intro small
      exact (matching (atom 0 i j) e small).trans
        ((Truncate.codedAtomic code r ⟨i,j,.inl rfl⟩).trans
          (Coded.equality (num 0) left right))
    · intro small
      exact (matching (atom 1 i j) e small).trans
        ((Truncate.codedAtomic code r ⟨i,j,.inr rfl⟩).trans
          (Coded.membership (num 0) left right))
  refine ⟨code,fresh,logical,newAtoms,matching,reading,?_⟩
  intro c e admitted small member
  exact (preserved c e small member).trans
    (reading c e (RankBoolean.formed member) admitted small)

/-- A formed leaf outside the strict bound is universal once all
atomic degrees are below the bound. -/
theorem outsideUniversal {c : M}
    (large : le (num 16) r) (formed : WF c) (leaf : Free.Leaf c)
    (outside : ¬ RankSlice.Family r c) :
    ∃ i a, c = atom 4 i a ∧ WF a := by
  obtain ⟨i,a,equal | equal | equal⟩ := leaf
  · exact (outside ((AtomicPrefix.family ⟨i,a,.inl equal⟩).mono large)).elim
  · exact (outside ((AtomicPrefix.family ⟨i,a,.inr equal⟩).mono large)).elim
  · exact ⟨i,a,equal,NormImages.wfAll (equal ▸ formed)⟩

/-- Only positive source degrees are bounded. All low negative
sources are preserved from the one supplied table, and every high
negative universal is false in the very same truncated table. -/
theorem restore
    (large : le (num 16) r)
    (positive : ∀ c e, mark p c e → RankSlice.Family r c)
    (negativeWF : ∀ c e, mark s c e → WF c)
    (negativeLeaf : ∀ c e, mark s c e → Free.Leaf c)
    (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h p v cut old)
    (atoms : Coded.TableAtoms h cut old) :
    ∃ fresh, GlobalFiniteTable h p s cut fresh ∧
      Coded.TableAtoms h cut fresh ∧
      ∀ c e, Assignment.Admissible (names h) e →
        lt (pair c e) cut → RankBoolean.Hull r c →
        (mark fresh c e ↔ mark old c e) := by
  classical
  obtain ⟨code,fresh,logical,newAtoms,matching,_,preserved⟩ :=
    truncateTable (r := r) table atoms
  have signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (mark p c e → mark fresh c e) ∧ (mark s c e → ¬ mark fresh c e) := by
    intro c e admitted small
    constructor
    · intro hit
      exact (preserved c e admitted small (RankBoolean.base (positive c e hit))).mpr
        ((table.asserts admitted small).1 hit)
    · intro hit yes
      by_cases member : RankSlice.Family r c
      · exact (table.asserts admitted small).2 (right.keeps member hit)
          ((preserved c e admitted small (RankBoolean.base member)).mp yes)
      · obtain ⟨i,a,equal,wf⟩ :=
          outsideUniversal large (negativeWF c e hit) (negativeLeaf c e hit) member
        subst c
        obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
        obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i a)
        have lower := ((Truncate.head (Coded.terminalDefined code) wf graph rank).mp
          ((matching (atom 4 i a) e small).mp yes)).2
        exact member ⟨RawTree.wfAllIntro i wf,degree,rank,lower⟩
  have restored : GlobalFiniteTable h p s cut fresh := by
    refine ⟨?_,logical.2⟩
    intro c e admitted small
    obtain ⟨row,actual,reads⟩ := logical.1 c e admitted small
    refine ⟨row,⟨⟨actual.1.1,?_⟩,actual.2⟩,reads⟩
    intro d below
    have point := MultiArchiveMax.pointSmall (lt_succ.mp below) small
    have asserted := signs d e admitted point
    exact ⟨fun hit => (reads d below).mpr (asserted.1 hit),
      fun hit yes => asserted.2 hit ((reads d below).mp yes)⟩
  exact ⟨fresh,restored,newAtoms,preserved⟩

/-- The lower joint theorem is applied to a genuinely clipped live
support, augmented with the actual atomic signs at this query cut.
Its result is then lifted over all high negative sources. -/
theorem fromJoint
    (source : Live h p s)
    (large : le (num 16) r)
    (positive : ∀ c e, mark p c e → RankSlice.Family r c)
    (joint : Joint h r) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t ∧ Coded.TableAtoms h cut t := by
  obtain ⟨v,right⟩ := RankSlice.clip s r
  have left : RankSlice.Slice p r p :=
    fun c e => ⟨fun hit => ⟨hit,positive c e hit⟩,fun hit => hit.1⟩
  have lower := rankedPersistent source left right
  obtain ⟨a,d,ranked,keep,covers⟩ := AtomicPrefix.attachRanked lower large cut
  obtain ⟨old,table⟩ := joint a d ranked cut
  have atoms := covers.tableAtoms table
  obtain ⟨fresh,complete,newAtoms,_⟩ := restore large positive
    (fun c e hit => source.formed (.inr hit))
    (fun c e hit => source.leaf (.inr hit)) right (table.pull keep) atoms
  exact ⟨fresh,complete,newAtoms⟩

#print axioms encodedLaws
#print axioms truncateTable
#print axioms restore
#print axioms fromJoint
end LTF.RULES.RankTail.NegativeLift
