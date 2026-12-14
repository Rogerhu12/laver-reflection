import LTF.RULES.KeyAgreement
import LTF.RULES.RawPaired

/-! The actual internal substitution program is read at its two
correct assignments. Protected binders retain their syntactic names,
and free names are replaced by their actual lookup values. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Safe Subst)
open Diagonal (atom)
open Aliases (Adds)
open Norm (EqualScope)
open SubstitutionEnv (Replaces)
variable {M : Type} [Ops M] [IsPA M]
variable {x y u w e f a d k r i j : M}

theorem Index.substituted (relation : Replaces x y e f)
    (vx : ¬ bit u x) (vy : ¬ bit u y)
    (rename : Replacement.changeIndex x y i j)
    (source : Index u f i k) : Index u e j k := by
  rcases rename with ⟨rfl,rfl⟩ | ⟨different,rfl⟩
  · rcases source with ⟨hidden,_⟩ | ⟨_,z,hz,eq⟩
    · exact (vx hidden).elim
    · exact .inr ⟨vy,z,(SubstitutionEnv.index relation (.inl ⟨rfl,rfl⟩) z).mp hz,eq⟩
  · rcases source with ⟨hidden,eq⟩ | ⟨visible,z,hz,eq⟩
    · exact .inl ⟨hidden,eq⟩
    · exact .inr ⟨visible,z,
        (SubstitutionEnv.index relation (.inr ⟨different,rfl⟩) z).mp hz,eq⟩

/-- No external syntax code or standard recursion is used. The three
premises are the original internal WF, capture check, and substitution
run. Both sides may use different codes for the same protection set. -/
theorem substitution (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (relation : Replaces x y e f) (scope : EqualScope u w)
    (vx : ¬ bit u x) (vy : ¬ bit u y)
    (left : Graph u f a k) (right : Graph w e d r) : k = r := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let ds := RawRec.runDef (M := M) B.Raw.safe
  let du := RawRec.runDef (M := M) B.Raw.subst
  let P := fun a => ∀ d u w k r, WF a → Safe x y a → Subst x y a d →
    EqualScope u w → ¬ bit u x → ¬ bit u y →
    Graph u f a k → Graph w e d r → k = r
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold WF
      apply app₂ dw
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · unfold Safe
      apply app₂ ds
      · apply dt_pair
        · apply dt_const
        · apply dt_pair
          · apply dt_const
          · apply dt_var
      · apply dt_const
    apply dp_imp
    · unfold Subst
      apply app₂ du
      · apply dt_pair
        · apply dt_const
        · apply dt_pair
          · apply dt_const
          · apply dt_var
      · apply dt_var
    apply dp_imp
    · unfold EqualScope
      apply dp_all
      apply dp_iff <;> apply dp_bit <;> apply dt_var
    apply dp_imp
    · apply dp_not
      apply dp_bit
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply dp_not
      apply dp_bit
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P a from this d u w k r wf safe sub scope vx vy left right
  apply strong_induction_on a dp
  intro a ih d u w k r wf safe sub scope vx vy left right
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨p,q,ip,jq,rfl⟩ := RawTree.substEq sub
    obtain ⟨_,_,rfl,xi,xj⟩ := left.eq
    obtain ⟨_,_,rfl,yi,yj⟩ := right.eq
    rw [Index.unique ((xi.substituted relation vx vy ip).move scope
        (fun _ _ _ => Iff.rfl)) yi,
      Index.unique ((xj.substituted relation vx vy jq).move scope
        (fun _ _ _ => Iff.rfl)) yj]
  · obtain ⟨p,q,ip,jq,rfl⟩ := RawTree.substMem sub
    obtain ⟨_,_,rfl,xi,xj⟩ := left.mem
    obtain ⟨_,_,rfl,yi,yj⟩ := right.mem
    rw [Index.unique ((xi.substituted relation vx vy ip).move scope
        (fun _ _ _ => Iff.rfl)) yi,
      Index.unique ((xj.substituted relation vx vy jq).move scope
        (fun _ _ _ => Iff.rfl)) yj]
  · obtain ⟨p,sp,rfl⟩ := RawTree.substNeg sub
    obtain ⟨_,rfl,xi⟩ := left.neg
    obtain ⟨_,rfl,yi⟩ := right.neg
    rw [ih i (Choice.negSmall i) p u w _ _ wi (RawTree.safeNeg safe) sp
      scope vx vy xi yi]
  · obtain ⟨p,q,sp,sq,rfl⟩ := RawTree.substImp sub
    obtain ⟨si,sj⟩ := RawTree.safeImp safe
    obtain ⟨_,_,rfl,xi,xj⟩ := left.imp
    obtain ⟨_,_,rfl,yi,yj⟩ := right.imp
    rw [ih i (Choice.leftSmall 3 i j) p u w _ _ wi si sp scope vx vy xi yi,
      ih j (Choice.rightSmall 3 i j) q u w _ _ wj sj sq scope vx vy xj yj]
  · rcases RawTree.substAll sub with ⟨atName,output⟩ | ⟨different,p,sp,rfl⟩
    · subst i
      subst d
      obtain ⟨u',_,rfl,au,xi⟩ := left.all
      obtain ⟨w',_,rfl,aw,yi⟩ := right.all
      obtain ⟨z,_,change⟩ := relation
      have hidden : bit u' x := (au x).mpr (.inr rfl)
      have same : Outside u' f e :=
        fun i visible z => (Outside.changed hidden change i visible z).symm
      rw [uniform (scope.more au aw) same xi yi]
    · rcases RawTree.safeAll safe with equal | ⟨_,sj,other | absent⟩
      · exact (different equal).elim
      · obtain ⟨u',_,rfl,au,xi⟩ := left.all
        obtain ⟨w',_,rfl,aw,yi⟩ := right.all
        have nx : ¬ bit u' x :=
          fun hit => ((au x).mp hit).elim vx (Ne.symm different)
        have ny : ¬ bit u' y :=
          fun hit => ((au y).mp hit).elim vy (Ne.symm other)
        rw [ih j (Choice.rightSmall 4 i j) p u' w' _ _ wj sj sp
          (scope.more au aw) nx ny xi yi]
      · have fixed := RawTree.substFixed wj absent sp
        subst p
        obtain ⟨u',_,rfl,au,xi⟩ := left.all
        obtain ⟨w',_,rfl,aw,yi⟩ := right.all
        obtain ⟨z,_,change⟩ := relation
        have same : Reads w' j e f :=
          Reads.changed (RawTree.absentOfNotFree absent) change
        have symmetric : Reads u' j f e := by
          intro t visible free z
          have target : ¬ bit w' t :=
            fun hit => visible (((scope.more au aw) t).mpr hit)
          exact (same t target free z).symm
        rw [agreement wj (scope.more au aw) symmetric xi yi]

theorem substituted (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (relation : Replaces x y e f)
    (left : Graph (num 0) f a k) (right : Graph (num 0) e d r) : k = r :=
  substitution wf safe sub relation (fun _ => Iff.rfl)
    (fun hit => not_lt_zero _ (Names.bit_lt hit))
    (fun hit => not_lt_zero _ (Names.bit_lt hit)) left right

#print axioms substitution
#print axioms substituted
end LTF.RULES.Key
