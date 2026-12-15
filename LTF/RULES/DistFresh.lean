import LTF.RULES.DistSyntax
import LTF.RULES.DistCode
import LTF.RULES.LivePaired
import LTF.H6.FreeUpdate
import LTF.H6.FreeInversion
import LTF.RULES.SubstitutionEnv

/-! Fresh-name agreement for the original Free semantics. Changing an
absent variable may affect which formulas are undecided, but cannot
turn a persistent positive sign into a persistent negative sign.
The Boolean step synchronizes two actual compatible completions. -/
namespace LTF.RULES.DistFresh
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Free
open LTF.H6.Diagonal (atom Lookup)
open LTF.H6.Choice (negCode chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)

variable {M : Type} [Ops M] [IsPA M]
variable {h x c e f i z u v : M}

def Except (x e f : M) := ∀ i, i ≠ x → ∀ z, Lookup e i z ↔ Lookup f i z

theorem Except.symm (h : Except x e f) : Except x f e :=
  fun i ne z => (h i ne z).symm

theorem changeOutside (step : Assignment.Change e i z u) {j : M} (ne : j ≠ i) (a : M) :
    Lookup u j a ↔ Lookup e j a :=
  SubstitutionEnv.away step ne

theorem updatedExcept (same : Except x e f)
    (left : Assignment.Change e i z u) (right : Assignment.Change f i z v) :
    Except x u v := by
  intro j nx a
  by_cases ji : j = i
  · subst j
    constructor
    · intro value
      rw [Diagonal.unique value left.1]
      exact right.1
    · intro value
      rw [Diagonal.unique value right.1]
      exact left.1
  · exact (changeOutside left ji a).trans
      ((same j nx a).trans (changeOutside right ji a).symm)

theorem updatedSame (same : Except x e f)
    (left : Assignment.Change e x z u) (right : Assignment.Change f x z v) :
    Copy.Same u v := by
  intro j a
  by_cases jx : j = x
  · subst j
    constructor
    · intro value
      rw [Diagonal.unique value left.1]
      exact right.1
    · intro value
      rw [Diagonal.unique value right.1]
      exact left.1
  · exact updatedExcept same left right j jx a

theorem equivalentConflict (same : Copy.Same e f)
    (yes : Positive (names h) (chart selector) c e)
    (no : Negative (names h) (chart selector) c f) : False :=
  SubstitutionEnv.opposite same yes no

private theorem eqConflict {i j : M} (absent : Absent x (atom 0 i j)) (same : Except x e f)
    (yes : Positive (names h) (chart selector) (atom 0 i j) e)
    (no : Negative (names h) (chart selector) (atom 0 i j) f) : False := by
  have fresh := RawTree.absentEq absent
  have move := (SubstitutionEnv.equalityOfReads
    (D := names h) (W := chart selector)
    (same i (Ne.symm fresh.1)) (same j (Ne.symm fresh.2))).1
  exact Free.exclude (move.mp yes) no

private theorem memConflict {i j : M} (absent : Absent x (atom 1 i j)) (same : Except x e f)
    (yes : Positive (names h) (chart selector) (atom 1 i j) e)
    (no : Negative (names h) (chart selector) (atom 1 i j) f) : False := by
  have fresh := RawTree.absentMem absent
  have move := (SubstitutionEnv.membershipOfReads
    (D := names h) (W := chart selector)
    (same i (Ne.symm fresh.1)) (same j (Ne.symm fresh.2))).1
  exact Free.exclude (move.mp yes) no

theorem cross (wf : WF c) (absent : Absent x c) (same : Except x e f)
    (yes : Positive (names h) (chart selector) c e)
    (no : Negative (names h) (chart selector) c f) : False := by
  let R := fun c => ∀ x e f, Fresh x c → Except x e f →
    ¬ (Positive (names h) (chart selector) c e ∧ Negative (names h) (chart selector) c f)
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold Fresh WF Absent
      apply dp_and
      · apply app₂ dw
        · apply dt_var
        · apply dt_const
      · apply app₂ df
        · apply dt_pair <;> apply dt_var
        · apply dt_const
    apply dp_imp
    · unfold Except
      apply dp_all
      apply dp_imp
      · apply dp_not
        apply dp_eq <;> apply dt_var
      apply dp_all
      apply dp_iff
      · apply Assignment.dpLookup <;> apply dt_var
      · apply Assignment.dpLookup <;> apply dt_var
    apply dp_not
    apply dp_and
    · apply DistCode.positiveDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
    · apply DistCode.negativeDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var
  suffices done : R c from done x e f ⟨wf,absent⟩ same ⟨yes,no⟩
  apply strong_induction_on c dp
  intro c ih x e f fresh same signed
  have boolean (nonleaf : ¬ Leaf c) : False :=
    LivePaired.booleanCase (defined x) (fun _ q => shape q)
      (fun _ q => underNeg q) (fun _ _ q => underImp q) fresh nonleaf
      (fun d hd fd _ pos neg => ih d hd x e f fd same ⟨pos,neg⟩)
      (fun d hd fd _ pos neg => ih d hd x f e fd same.symm ⟨pos,neg⟩)
      signed.1 signed.2
  obtain ⟨i,j,kind⟩ := RawTree.wfCases fresh.1
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,wfj⟩
  · exact eqConflict fresh.2 same signed.1 signed.2
  · exact memConflict fresh.2 same signed.1 signed.2
  · exact boolean (fun leaf => leaf.notNeg rfl)
  · exact boolean (fun leaf => leaf.notImp rfl)
  · obtain ⟨z,dz,_,v,nv,bad⟩ := selectorCounter signed.2
    obtain ⟨u,nu⟩ := Choice.nextExists e i z
    have good := positiveInstance signed.1 dz nu
    by_cases ix : i = x
    · subst i
      exact equivalentConflict (updatedSame same nu.1 nv.1) good bad
    · exact ih j (Choice.rightSmall 4 i j) x u v
        ⟨wfj,RawTree.absentAll ix fresh.2⟩ (updatedExcept same nu.1 nv.1) ⟨good,bad⟩

theorem crossChange (wf : WF c) (absent : Absent x c)
    (step : Assignment.Change e x z f)
    (yes : Positive (names h) (chart selector) c e)
    (no : Negative (names h) (chart selector) c f) : False :=
  cross wf absent (fun i ne a => (changeOutside step ne a).symm) yes no

#print axioms updatedSame
#print axioms cross
#print axioms crossChange
end LTF.RULES.DistFresh
