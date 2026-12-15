import LTF.RULES.RankTailJoint

/-! Persistent joint completion has a uniform finite challenge for
each internal source-point prefix. Exact bounded projections and PA
finite persistence supply the implication; no arbitrary low-challenge
mask is assumed to have a checked completion. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s u v cut t b k : M}

/-- Keep precisely the source pairs queried by the joint table. -/
def PointSlice (p cut u : M) :=
  ∀ c e, mark u c e ↔ lt (pair c e) cut ∧ mark p c e

theorem pointSlice (p cut : M) :
    ∃ u, lt u (pow (num 2) cut) ∧ PointSlice p cut u := by
  have defined : Definable (fun z : M => bit p z) := by
    unfold Definable
    exact dp_bit (dt_const p) (dt_var 0)
  obtain ⟨u,small,matching⟩ := comprehension defined cut
  have exactBits (z : M) : bit u z ↔ lt z cut ∧ bit p z := by
    constructor
    · intro hit
      by_cases low : lt z cut
      · exact ⟨low,(matching z low).mp hit⟩
      obtain ⟨q,_,a,_,equal⟩ := hit
      have high : le (pow (num 2) z) u := by
        rw [equal]
        exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
          (le_add_right (pair z q) a)
      exact (not_lt_of_le
        (le_trans (pow_le_pow_two (le_of_not_lt low)) high) small).elim
    · rintro ⟨low,hit⟩
      exact (matching z low).mpr hit
  exact ⟨u,small,fun c e => exactBits (pair c e)⟩

theorem pointSlicesInclude (left : PointSlice p cut u) (right : PointSlice s cut v) :
    Free.Includes u v p s :=
  ⟨fun c e hit => ((left c e).mp hit).2,
    fun c e hit => ((right c e).mp hit).2⟩

/-- Every support assertion inspected by a local projection lies
inside the original point prefix. All raw-rule fields and the
global key comparison are preserved literally. -/
theorem GlobalFiniteTable.restorePoints
    (table : GlobalFiniteTable h u v cut t)
    (left : PointSlice p cut u) (right : PointSlice s cut v) :
    GlobalFiniteTable h p s cut t := by
  refine ⟨?_,table.2⟩
  intro c e admitted small
  obtain ⟨a,checked,matching⟩ := table.1 c e admitted small
  refine ⟨a,⟨⟨checked.1.1,?_⟩,checked.2⟩,matching⟩
  intro d low
  have point := MultiArchiveMax.pointSmall (lt_succ.mp low) small
  exact ⟨fun hit => (checked.1.2 d low).1 ((left d e).mpr ⟨point,hit⟩),
    fun hit => (checked.1.2 d low).2 ((right d e).mpr ⟨point,hit⟩)⟩

def NoJoint (h cut p s : M) :=
  ∀ t, ¬ GlobalFiniteTable h p s cut t

theorem noJointDefined (h cut : M) : Definable₂ (NoJoint h cut) := by
  unfold Definable₂ NoJoint
  apply dp_all
  exact dp_not (app₄ (tableDefined h) (dt_var 1) (dt_var 2)
    (dt_const cut) (dt_var 0))

theorem NoJoint.project (bad : NoJoint h cut p s)
    (left : PointSlice p cut u) (right : PointSlice s cut v) :
    NoJoint h cut u v :=
  fun t table => bad t (table.restorePoints left right)

/-- A bounded failed projection recurring at every challenge becomes
one actual RankedLive seed. Its mask extensions retain Closed r. -/
theorem extractNoJoint
    (every : ∀ b, ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      NoJoint h cut p s) :
    ∃ p s, RankedLive h r p s ∧ NoJoint h cut p s := by
  apply collectRanked (noJointDefined h cut) (pow (num 2) cut)
  intro b
  obtain ⟨p,s,mask,closed,bad⟩ := every b
  obtain ⟨u,smallU,left⟩ := pointSlice p cut
  obtain ⟨v,smallV,right⟩ := pointSlice s cut
  exact ⟨u,v,smallU,smallV,bad.project left right,
    p,s,mask,pointSlicesInclude left right,closed⟩

/-- The challenge is chosen before any finite mask in the strict
family. Only the proved persistent Joint premise is consumed. -/
theorem Joint.eventually (joint : Joint h r) (cut : M) :
    ∃ b, ∀ p s, Mask h b p s → RankPersistent.Closed r p s →
      ∃ t, GlobalFiniteTable h p s cut t := by
  apply Classical.byContradiction
  intro none
  have every (b : M) : ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
      NoJoint h cut p s := by
    apply Classical.byContradiction
    intro absent
    apply none
    refine ⟨b,?_⟩
    intro p s mask closed
    apply Classical.byContradiction
    intro noTable
    exact absent ⟨p,s,mask,closed,fun t table => noTable ⟨t,table⟩⟩
  obtain ⟨p,s,source,bad⟩ := extractNoJoint every
  obtain ⟨t,table⟩ := joint p s source cut
  exact bad t table

theorem Joint.eventuallyAbove (joint : Joint h r) (cut : M) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Mask h b p s → RankPersistent.Closed r p s →
      ∃ t, GlobalFiniteTable h p s cut t := by
  obtain ⟨bound,good⟩ := joint.eventually cut
  exact ⟨bound,fun b larger p s mask closed =>
    good p s (weakenBound mask larger) closed⟩

/-- The eventual finite formulation is equivalent to the same
persistent induction predicate, with all quantifiers internal. -/
theorem jointCriterion :
    Joint h r ↔
      ∀ cut, ∃ b, ∀ p s, Mask h b p s → RankPersistent.Closed r p s →
        ∃ t, GlobalFiniteTable h p s cut t := by
  constructor
  · intro joint cut
    exact joint.eventually cut
  · intro eventual p s source cut
    obtain ⟨b,complete⟩ := eventual cut
    obtain ⟨u,v,mask,keep,closed⟩ := source b
    obtain ⟨t,table⟩ := complete u v mask closed
    exact ⟨t,table.pull keep⟩

#print axioms pointSlice
#print axioms GlobalFiniteTable.restorePoints
#print axioms extractNoJoint
#print axioms Joint.eventually
#print axioms jointCriterion
end LTF.RULES.RankTail
