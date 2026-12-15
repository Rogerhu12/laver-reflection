import LTF.TOPJOIN.OrbitCode

/-! The common shift has room for all required iterates of the first
cut. The induction is performed in the given PA model. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f} {e' : M}

theorem firstSaved (a : Seed R o) : SavedAt o (num 0) first := by
  apply (savedAt_iff a (zero_le _)).mpr
  obtain ⟨x,t,q⟩ := a.firstCut.stored
  rw [stageZero]
  rw [zero_add] at q
  exact ⟨x,t,q.1⟩

theorem stepSaved (a : Seed R o) (t : le (S i) D)
    (moved : Mates f x o) (r : SavedAt o i x) :
    SavedAt o (S i) (shift x) := by
  obtain ⟨y,j,b⟩ := (savedAt_iff a
    (le_trans (le_of_lt (lt_succ_self i)) t)).mp r
  have lim := le_trans (le_of_lt (stageLimit a t)) o.point.bound
  rw [stageSucc] at lim
  have sm := scopeLive o (le_of_lt (stageLimit a t))
  apply (savedAt_iff a t).mpr
  refine ⟨_,moved.read j,?_⟩
  rw [stageSucc,← timeShift o R.drive lim]
  apply (slots g p).valid b (Pinned.rowAt R.drive o)
  rw [timeShift o R.drive lim]
  rw [stageSucc] at sm
  exact sm

theorem allSaved (a : Seed R o) (m : Matched f k o)
    (i : M) (bound : le i D) (x : M) (tr : Track i x) (l : lt x k) : SavedAt o i x := by
  let F := fun i => le i D → ∀ x, Track i x → lt x k → SavedAt o i x
  have desc : Definable F := by
    unfold Definable F le
    repeat' first
      | apply app₂ trackDef
      | apply app₂ (savedAtDef o)
      | apply dp_imp
      | apply dp_all
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  have ind : F i := by
    apply induction_on i desc
    · intro _ y e _
      rw [Track.unique e firstIn]
      exact firstSaved a
    intro j prev b y e v
    obtain ⟨x,jx⟩ := atIndex j
    have eq := e.unique jx.next
    subst y
    exact stepSaved a b (m _ v) (prev (le_trans (le_of_lt (lt_succ_self _)) b) x jx
      (lt_trans (shiftLt _) v))
  exact ind bound x tr l

theorem earlierContains (a : Earlier o i z)
    (r : SlotAt o z y) (h : (slots g p).ok (o.atTime i (num 0)) x) :
    presentIn p raw (o.point.col (num 0)) x y := by
  obtain ⟨v,j,t⟩ := a.stored
  rw [r.unique j]
  exact t.includes o.point.front.base (scopeLe o (le_of_lt a.old))
    (o.point.front.bound (zero_le _)) h

theorem movedMember (sc : Scored c g p v hi k n u w.point o.point last.point)
    (m : Matched f k o) (drive : Drive c.series (num 3) f)
    (h : Earlier o i x) (r : lt (add (add i (num 3)) (num 3)) o.point.time) :
    MemberAt k (bit u) x (shift x) := by
  intro l
  have hit := m _ (lt_trans addressRight l)
  obtain ⟨z,t,q⟩ := h.stored
  exact (memRead sc l t (hit.read t)).mpr
    (earlierContains (shiftCut drive h r hit) (hit.read t) q.1)

theorem movesAt (sc : Scored c g p v hi k n u w.point o.point last.point)
    (a : Seed R o) (m : Matched f k o) : MovesAt D k (bit u) := by
  refine ⟨movedMember sc m R.drive a.firstCut ?_,
    movedMember sc m R.drive a.lowerCut ?_,?_⟩
  · rw [zero_add,← num_add]
    exact lt_of_le_of_lt (le_add_left ..)
      (lt_of_lt_of_le (stageLt D (by decide : 6 < 20)) a.1)
  · rw [stageStep,stageStep]
    exact lt_of_lt_of_le (stageLt D (by decide)) a.1
  intro i x l t h
  obtain ⟨y,r,ok⟩ := (savedAt_iff a l).mp
    (allSaved a m i l x t (lt_trans addressLeft h))
  have below : le (stage i 3) (stage D 4) :=
    le_trans (add_le_add_right (mul_le_mul_left l _) _)
      (stageLe D (by decide : 3 ≤ 4))
  have sm := scopeLive o (le_trans (stageLe D (by decide : 4 ≤ 20)) a.1)
  have next : le (o.atTime (stage i 3) (num 0)) (o.atTime (stage D 4) (num 0)) :=
    T.act_mono (highLe _ below (R.stageLimit (by decide)))
  exact (memRead sc h r a.2.2.2.1).mpr
    (earlierContains a.lowerCut a.2.2.2.1 ((slots g p).extend ok next sm))

#print axioms movesAt
end LTF.TOPJOIN
