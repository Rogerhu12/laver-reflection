import LTF.RULES.KeyUnique
import LTF.RULES.RawFreeCases

/-! Value-key equality needs only agreement at the actual free names.
The protection scope removes names from this requirement. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Absent)
open Diagonal (Lookup atom)
open Aliases (Adds)
open Norm (EqualScope)
variable {M : Type} [Ops M] [IsPA M]
variable {u v e f c d r i x z : M}

def Reads (u c e f : M) :=
  ∀ i, ¬ bit u i → Runs B.Raw.free (pair i c) (num 1) →
    ∀ z, Lookup e i z ↔ Lookup f i z

theorem readsDefined : Definable₄ (Reads (M := M)) := by
  unfold Definable₄ Reads
  apply dp_all
  apply dp_imp
  · apply dp_not
    apply dp_bit <;> apply dt_var
  apply dp_imp
  · apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    · apply dt_pair <;> apply dt_var
    · apply dt_const
  apply dp_all
  apply dp_iff <;> apply Assignment.dpLookup <;> apply dt_var

theorem Index.agree (scope : EqualScope u v)
    (same : ¬ bit u i → ∀ z, Lookup e i z ↔ Lookup f i z)
    (h : Index u e i d) : Index v f i d := by
  rcases h with ⟨hidden,eq⟩ | ⟨visible,z,hz,eq⟩
  · exact .inl ⟨(scope i).mp hidden,eq⟩
  · exact .inr ⟨fun hit => visible ((scope i).mpr hit),
      z,(same visible z).mp hz,eq⟩

theorem Reads.neg (same : Reads u (Choice.negCode c) e f) : Reads u c e f :=
  fun i visible free z => same i visible (RawTree.freeNeg free) z

theorem Reads.left {a b : M} (same : Reads u (atom 3 a b) e f) : Reads u a e f :=
  fun i visible free z => same i visible (RawTree.freeImpLeft free) z

theorem Reads.right {a b : M} (same : Reads u (atom 3 a b) e f) : Reads u b e f :=
  fun i visible free z => same i visible (RawTree.freeImpRight free) z

theorem Reads.binder (same : Reads u (atom 4 i c) e f) (adds : Adds u i v) :
    Reads v c e f := by
  intro j visible free z
  have old : ¬ bit u j := fun hit => visible ((adds j).mpr (.inl hit))
  have different : i ≠ j := fun eq => visible ((adds j).mpr (.inr eq.symm))
  exact same j old (RawTree.freeAll different free) z

theorem Reads.changed (absent : Absent x c) (step : Assignment.Change e x z f) :
    Reads u c e f := by
  intro i _ free a
  have different : i ≠ x := by
    intro eq
    rw [eq] at free
    exact RawTree.absentNotFree absent free
  exact (SubstitutionEnv.away step different).symm

/-- Agreement concerns only unprotected actual free occurrences.
Protected names may have unrelated lookup values. -/
theorem agreement (wf : WF c) (scope : EqualScope u v) (same : Reads u c e f)
    (left : Graph u e c d) (right : Graph v f c r) : d = r := by
  let P := fun c => ∀ u v d r, WF c → EqualScope u v → Reads u c e f →
    Graph u e c d → Graph v f c r → d = r
  have dp : Definable P := by
    unfold Definable P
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
    · unfold EqualScope
      apply dp_all
      apply dp_iff <;> apply dp_bit <;> apply dt_var
    apply dp_imp
    · apply app₄ readsDefined <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P c from this u v d r wf scope same left right
  apply strong_induction_on c dp
  intro c ih u v d r wf scope same left right
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.eq
    obtain ⟨_,_,rfl,yi,yj⟩ := right.eq
    rw [Index.unique (xi.agree scope
        (fun visible z => same i visible (RawTree.freeEqLeft i j) z)) yi,
      Index.unique (xj.agree scope
        (fun visible z => same j visible (RawTree.freeEqRight j i) z)) yj]
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.mem
    obtain ⟨_,_,rfl,yi,yj⟩ := right.mem
    rw [Index.unique (xi.agree scope
        (fun visible z => same i visible (RawTree.freeMemLeft i j) z)) yi,
      Index.unique (xj.agree scope
        (fun visible z => same j visible (RawTree.freeMemRight j i) z)) yj]
  · obtain ⟨_,rfl,xi⟩ := left.neg
    obtain ⟨_,rfl,yi⟩ := right.neg
    rw [ih i (Choice.negSmall i) u v _ _ wi scope same.neg xi yi]
  · obtain ⟨_,_,rfl,xi,xj⟩ := left.imp
    obtain ⟨_,_,rfl,yi,yj⟩ := right.imp
    rw [ih i (Choice.leftSmall 3 i j) u v _ _ wi scope same.left xi yi,
      ih j (Choice.rightSmall 3 i j) u v _ _ wj scope same.right xj yj]
  · obtain ⟨u',_,rfl,au,xi⟩ := left.all
    obtain ⟨v',_,rfl,av,yi⟩ := right.all
    rw [ih j (Choice.rightSmall 4 i j) u' v' _ _ wj
      (scope.more au av) (same.binder au) xi yi]

theorem absentChange (wf : WF c) (absent : Absent x c)
    (step : Assignment.Change e x z f)
    (left : Graph u e c d) (right : Graph u f c r) : d = r :=
  agreement wf (fun _ => Iff.rfl) (Reads.changed absent step) left right

#print axioms agreement
#print axioms absentChange
end LTF.RULES.Key
