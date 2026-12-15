import LTF.RULES.RankTailObservationTarget

/-! Original visibility is a property of the complete key class,
not of one requested spelling or environment. This gives an exact
boundary for a protected raw instance's changed conclusion. -/
namespace LTF.RULES.RankTail.ObservationPatch
open LTF.A.Model LTF.H6
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h nodes priority degree chosen c e key rank : M}

theorem keyKept (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wf : WF c) (atRank : Degree c rank) (within : le rank priority)
    (origin : Key.Graph (num 0) e c key)
    (visible : Visible h nodes key) :
    Truncate.Read (Terminal P h nodes priority degree chosen) c e ↔
      Truncate.Read P c e := by
  obtain ⟨d,f,formed,typed,point,other⟩ := visible
  obtain ⟨otherDegree,otherRank⟩ := KeyDegree.total d
  have same := Key.measureCoincide wf origin other atRank otherRank
  have actualRank : Degree d rank := same.symm ▸ otherRank
  have member : RankBoolean.Hull (S priority) d :=
    RankBoolean.base ⟨formed,rank,actualRank,lt_succ.mpr within⟩
  have atVisible := priorityRead (degree := degree) predicate invisible member typed point
  have newSame :
      Truncate.Read (Terminal P h nodes priority degree chosen) c e ↔
        Truncate.Read (Terminal P h nodes priority degree chosen) d f :=
    (Truncate.readAt origin).trans (Truncate.readAt other).symm
  have oldSame : Truncate.Read P c e ↔ Truncate.Read P d f :=
    (Truncate.readAt origin).trans (Truncate.readAt other).symm
  exact newSame.trans (atVisible.trans oldSame.symm)

/-- A changed low conclusion has no small admitted WF spelling of
its key. An alternative encoding of the same environment does not
by itself repair this genuine visibility failure. -/
theorem changedInvisible (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wf : WF c) (atRank : Degree c rank) (within : le rank priority)
    (origin : Key.Graph (num 0) e c key)
    (before : Truncate.Read P c e)
    (after : ¬ Truncate.Read (Terminal P h nodes priority degree chosen) c e) :
    ¬ Visible h nodes key :=
  fun visible => after ((keyKept predicate invisible wf atRank within origin visible).mpr before)

theorem instanceInvisible {i y body tail env majorDegree : M}
    (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wf : WF body)
    (safe : LTF.LA2.Checker.Safe i y body)
    (sub : LTF.LA2.Checker.Subst i y body tail)
    (major : Degree (Diagonal.atom 4 i body) majorDegree)
    (within : le majorDegree priority)
    (before : Truncate.Read P tail env)
    (after : ¬ Truncate.Read (Terminal P h nodes priority degree chosen) tail env) :
    ∃ key, Key.Graph (num 0) env tail key ∧ ¬ Visible h nodes key := by
  obtain ⟨rank,atRank⟩ := KeyDegree.total tail
  obtain ⟨key,origin⟩ := Key.total env tail (num 0)
  have lower := KeyDegree.substitutedBelow wf safe sub major atRank
  exact ⟨key,origin,changedInvisible predicate invisible
    (RawTree.substWF wf sub) atRank (le_trans (.inl lower) within) origin before after⟩

theorem selfInvisible {i body env majorDegree : M}
    (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wf : WF body)
    (major : Degree (Diagonal.atom 4 i body) majorDegree)
    (within : le majorDegree priority)
    (before : Truncate.Read P body env)
    (after : ¬ Truncate.Read (Terminal P h nodes priority degree chosen) body env) :
    ∃ key, Key.Graph (num 0) env body key ∧ ¬ Visible h nodes key := by
  obtain ⟨rank,atRank⟩ := KeyDegree.total body
  obtain ⟨key,origin⟩ := Key.total env body (num 0)
  have lower := KeyDegree.forallBody wf major atRank
  exact ⟨key,origin,changedInvisible predicate invisible wf atRank
    (le_trans (.inl lower) within) origin before after⟩

#print axioms keyKept
#print axioms changedInvisible
#print axioms instanceInvisible
#print axioms selfInvisible
end LTF.RULES.RankTail.ObservationPatch
