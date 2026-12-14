import LTF.RULES.KeyShape

/-! Releasing a protected binder replaces its tagged name by the same
actual value on both sides. This compares two source codes; it does
not assert that an old protected key equals a new unprotected key. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Aliases (Adds)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {u v w e f e' f' i j k z a b c d p q : M}

theorem Index.bound (hidden : bit u i) (h : Index u e i k) : k = boundKey i := by
  rcases h with ⟨_,eq⟩ | ⟨visible,_,_,_⟩
  · exact eq
  · exact (visible hidden).elim

theorem Index.boundName (h : Index u e i (boundKey j)) : i = j := by
  rcases h with ⟨_,eq⟩ | ⟨_,z,_,eq⟩
  · exact (bound_inj eq).symm
  · exact (disjoint j z eq).elim

theorem Index.value (visible : ¬ bit u i) (read : Lookup e i z)
    (h : Index u e i k) : k = freeKey z := by
  rcases h with ⟨hidden,_⟩ | ⟨_,r,hr,eq⟩
  · exact (visible hidden).elim
  · rw [Diagonal.unique hr read] at eq
    exact eq

theorem Index.drop (adds : Adds u j v) (different : i ≠ j)
    (h : Index v e i k) : Index u e i k := by
  rcases h with ⟨hidden,eq⟩ | ⟨visible,z,hz,eq⟩
  · exact .inl ⟨((adds i).mp hidden).resolve_right different,eq⟩
  · exact .inr ⟨fun hit => visible ((adds i).mpr (.inl hit)),z,hz,eq⟩

/-- Equality of old name keys implies equality of the new name keys.
The two assignments may change independently. -/
def Refines (u e f v e' f' : M) :=
  ∀ i j k p q, Index u e i k → Index u f j k →
    Index v e' i p → Index v f' j q → p = q

private theorem indexDefined : Definable₄ (Index (M := M)) := by
  unfold Definable₄ Index boundKey freeKey
  repeat' first
    | apply Assignment.dpLookup
    | apply dp_bit
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem refinesDefined (e f e' f' : M) :
    Definable₂ (fun u v => Refines u e f v e' f') := by
  unfold Definable₂ Refines
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₄ indexDefined <;> first | apply dt_var | apply dt_const
  apply dp_imp
  · apply app₄ indexDefined <;> first | apply dt_var | apply dt_const
  apply dp_imp
  · apply app₄ indexDefined <;> first | apply dt_var | apply dt_const
  apply dp_imp
  · apply app₄ indexDefined <;> first | apply dt_var | apply dt_const
  apply dp_eq <;> apply dt_var

theorem Refines.more {u' v' : M} (h : Refines u e f v e' f')
    (old : Adds u i u') (new : Adds v i v') : Refines u' e f v' e' f' := by
  intro a b k p q left right left' right'
  by_cases ai : a = i
  · subst a
    have ki := left.bound ((old i).mpr (.inr rfl))
    rw [ki] at right
    have names : b = i := right.boundName
    subst b
    exact (left'.bound ((new i).mpr (.inr rfl))).trans
      (right'.bound ((new i).mpr (.inr rfl))).symm
  · have bi : b ≠ i := by
      intro eq
      subst b
      have ki := right.bound ((old i).mpr (.inr rfl))
      rw [ki] at left
      exact ai left.boundName
    exact h a b k p q (left.drop old ai) (right.drop old bi)
      (left'.drop new ai) (right'.drop new bi)

theorem Refines.release (adds : Adds u i v)
    (left : Assignment.Change e i z e') (right : Assignment.Change f i z f') :
    Refines v e f u e' f' := by
  intro a b k p q oldLeft oldRight newLeft newRight
  rcases oldLeft with ⟨hidden,rfl⟩ | ⟨visible,t,read,rfl⟩
  · have names : b = a := oldRight.boundName
    subst b
    by_cases stays : bit u a
    · exact (newLeft.bound stays).trans (newRight.bound stays).symm
    · have ai : a = i := ((adds a).mp hidden).resolve_left stays
      subst a
      exact (newLeft.value stays left.1).trans (newRight.value stays right.1).symm
  · rcases oldRight with ⟨_,eq⟩ | ⟨visible',t',read',eq⟩
    · exact (disjoint b t eq.symm).elim
    · have same : t' = t := (free_inj eq).symm
      subst t'
      have av : ¬ bit u a := fun hit => visible ((adds a).mpr (.inl hit))
      have bv : ¬ bit u b := fun hit => visible' ((adds b).mpr (.inl hit))
      have ai : a ≠ i := fun eq => visible ((adds a).mpr (.inr eq))
      have bi : b ≠ i := fun eq => visible' ((adds b).mpr (.inr eq))
      exact (newLeft.value av (left.2 a ai t read)).trans
        (newRight.value bv (right.2 b bi t read')).symm

/-- The common old graph controls two new traversals. -/
theorem transport (wf : WF a) (relation : Refines u e f v e' f')
    (oldLeft : Graph u e a d) (oldRight : Graph u f b d)
    (newLeft : Graph v e' a p) (newRight : Graph v f' b q) : p = q := by
  let P := fun a => ∀ b u v d p q, WF a → Refines u e f v e' f' →
    Graph u e a d → Graph u f b d →
    Graph v e' a p → Graph v f' b q → p = q
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold WF
      apply app₂ (RawRec.runDef (M := M) B.Raw.wf)
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₂ (refinesDefined e f e' f') <;> apply dt_var
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P a from this b u v d p q wf relation oldLeft oldRight newLeft newRight
  apply strong_induction_on a dp
  intro a ih b u v d p q wf relation oldLeft oldRight newLeft newRight
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨_,_,rfl,xi,xj⟩ := oldLeft.eq
    obtain ⟨m,n,rfl,yi,yj⟩ := oldRight.outputEq
    obtain ⟨_,_,rfl,xi',xj'⟩ := newLeft.eq
    obtain ⟨_,_,rfl,yi',yj'⟩ := newRight.eq
    rw [relation i m _ _ _ xi yi xi' yi',relation j n _ _ _ xj yj xj' yj']
  · obtain ⟨_,_,rfl,xi,xj⟩ := oldLeft.mem
    obtain ⟨m,n,rfl,yi,yj⟩ := oldRight.outputMem
    obtain ⟨_,_,rfl,xi',xj'⟩ := newLeft.mem
    obtain ⟨_,_,rfl,yi',yj'⟩ := newRight.mem
    rw [relation i m _ _ _ xi yi xi' yi',relation j n _ _ _ xj yj xj' yj']
  · obtain ⟨_,rfl,xi⟩ := oldLeft.neg
    obtain ⟨m,rfl,yi⟩ := oldRight.outputNeg
    obtain ⟨_,rfl,xi'⟩ := newLeft.neg
    obtain ⟨_,rfl,yi'⟩ := newRight.neg
    rw [ih i (Choice.negSmall i) m u v _ _ _ wi relation xi yi xi' yi']
  · obtain ⟨_,_,rfl,xi,xj⟩ := oldLeft.imp
    obtain ⟨m,n,rfl,yi,yj⟩ := oldRight.outputImp
    obtain ⟨_,_,rfl,xi',xj'⟩ := newLeft.imp
    obtain ⟨_,_,rfl,yi',yj'⟩ := newRight.imp
    rw [ih i (Choice.leftSmall 3 i j) m u v _ _ _ wi relation xi yi xi' yi',
      ih j (Choice.rightSmall 3 i j) n u v _ _ _ wj relation xj yj xj' yj']
  · obtain ⟨u',_,rfl,au,xj⟩ := oldLeft.all
    obtain ⟨n,u'',rfl,au',yj⟩ := oldRight.outputAll
    obtain ⟨v',_,rfl,av,xj'⟩ := newLeft.all
    obtain ⟨v'',_,rfl,av',yj'⟩ := newRight.all
    have oldMoved := yj.changeScope (fun t => (au' t).trans (au t).symm)
    have newMoved := yj'.changeScope (fun t => (av' t).trans (av t).symm)
    rw [ih j (Choice.rightSmall 4 i j) n u' v' _ _ _ wj
      (relation.more au av) xj oldMoved xj' newMoved]

theorem release (wf : WF a) (adds : Adds u i v)
    (left : Assignment.Change e i z e') (right : Assignment.Change f i z f')
    (oldLeft : Graph v e a d) (oldRight : Graph v f b d)
    (newLeft : Graph u e' a p) (newRight : Graph u f' b q) : p = q :=
  transport wf (Refines.release adds left right) oldLeft oldRight newLeft newRight

#print axioms transport
#print axioms release
end LTF.RULES.Key
