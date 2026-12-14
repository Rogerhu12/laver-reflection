import LTF.RULES.RankTailQFBooleanFinite
import LTF.RULES.RankTailArchive
import LTF.RULES.RankPersistent

/-! One coherent table for all bounded Boolean-UF(QF) observations.
The common original support is first built by finite signed
collection, then genuinely clipped to an internal degree family.
The clipping retains the original WF seed and every requested force.
Only the established original-Live completion is used. -/
namespace LTF.RULES.RankTail.QFBoolean
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {p s : M}

theorem simultaneousGlobal
    (source : Stable.Live (names (num 0)) (chart selector) p s)
    (sourceWF : ∀ c e, mark p c e ∨ mark s c e → LA2.Checker.WF c)
    (requested : M) :
    ∃ u v, Stable.Live (names (num 0)) (chart selector) u v ∧
      Free.Includes p s u v ∧
      (∀ c e, mark u c e ∨ mark v c e → LA2.Checker.WF c) ∧
      ∀ queries, ∃ table, GlobalFiniteTable (num 0) u v queries table ∧
        ∀ c e, Form c → Assignment.Admissible (names (num 0)) e →
          lt (pair c e) requested → lt (pair c e) queries →
          (mark table c e ↔ Value c e) := by
  obtain ⟨beforeP,beforeS,live,old,forced⟩ := simultaneous source requested
  let bound := add requested (add p s)
  have requestedRoom : le requested bound := le_add_right requested (add p s)
  have supportRoom : le (add p s) bound := le_add_left requested (add p s)
  have positiveRoom : le p bound := le_trans (le_add_right p s) supportRoom
  have negativeRoom : le s bound := le_trans (le_add_left p s) supportRoom
  have oldFamily (c e : M) (hit : mark p c e ∨ mark s c e) :
      RankSlice.Family bound c := by
    have wf := sourceWF c e hit
    obtain ⟨rank,degree⟩ := KeyDegree.total c
    have small : lt c bound := by
      rcases hit with yes | no
      · exact lt_trans (fst_lt_pair c e)
          (lt_of_lt_of_le (Names.bit_lt yes) positiveRoom)
      · exact lt_trans (fst_lt_pair c e)
          (lt_of_lt_of_le (Names.bit_lt no) negativeRoom)
    exact ⟨wf,rank,degree,lt_of_le_of_lt (KeyDegree.nonincrease wf degree) small⟩
  obtain ⟨u,v,left,right,ranked,transport⟩ := RankPersistent.prepare live bound
  have persistent : RankPersistent.RankedLive
      (names (num 0)) (chart selector) bound u v := ranked
  have includes : Free.Includes p s u v :=
    ⟨fun c e hit => left.keeps (oldFamily c e (.inl hit)) (old.1 c e hit),
      fun c e hit => right.keeps (oldFamily c e (.inr hit)) (old.2 c e hit)⟩
  have formedSupport : ∀ c e, mark u c e ∨ mark v c e → LA2.Checker.WF c :=
    fun c e hit => (persistent.closed c e hit).1
  have allForces (c e : M) (member : Form c)
      (typed : Assignment.Admissible (names (num 0)) e)
      (point : lt (pair c e) requested) : Free.Forces u v c e (Value c e) := by
    have wf := formed member
    obtain ⟨rank,degree⟩ := KeyDegree.total c
    have small : lt c bound :=
      lt_of_lt_of_le (lt_trans (fst_lt_pair c e) point) requestedRoom
    have family : RankSlice.Family bound c :=
      ⟨wf,rank,degree,lt_of_le_of_lt (KeyDegree.nonincrease wf degree) small⟩
    exact transport c e (Value c e) family (forced c e point member typed)
  refine ⟨u,v,persistent.live,includes,formedSupport,?_⟩
  intro queries
  obtain ⟨table,joint⟩ := oldJoint persistent.live formedSupport queries
  refine ⟨table,joint,?_⟩
  intro c e member typed requestedPoint queryPoint
  obtain ⟨row,checked,matching⟩ := joint.1 c e typed queryPoint
  exact (matching c (lt_succ_self c)).symm.trans
    (allForces c e member typed requestedPoint row checked.1)

#print axioms simultaneousGlobal
end LTF.RULES.RankTail.QFBoolean
