import LTF.RULES.DistFresh
import LTF.RULES.LivePaired

/-! Agreement on all actually free variables. This compares arbitrary
coded assignments directly, including differences at several absent
variables. It does not identify normalization outputs at different
environments. -/
namespace LTF.RULES.DistAgreement
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom Lookup)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)

variable {M : Type} [Ops M] [IsPA M]
variable {h c a d e f i z u v : M}

def Agree (c e f : M) :=
  ∀ i, Runs B.Raw.free (pair i c) (num 1) → ∀ z, Lookup e i z ↔ Lookup f i z

theorem Agree.symm (same : Agree c e f) : Agree c f e :=
  fun i free z => (same i free z).symm

theorem Agree.trans {g : M} (left : Agree c e f) (right : Agree c f g) : Agree c e g :=
  fun i free z => (left i free z).trans (right i free z)

def Related (e f c : M) := WF c ∧ Agree c e f

theorem defined (e f : M) : Definable (Related e f) := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  unfold Definable Related WF Agree
  apply dp_and
  · apply app₂ dw <;> definable
  · apply dp_all
    apply dp_imp
    · apply app₂ df
      · apply dt_pair <;> definable
      · exact dt_const _
    · apply dp_all
      apply dp_iff <;> apply Assignment.dpLookup <;> definable

theorem shape (related : Related e f c) :
    Free.Leaf c ∨ (∃ a, c = negCode a) ∨ ∃ a d, c = atom 3 a d := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases related.1
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,_,_⟩ | ⟨eq,_⟩
  · exact .inl ⟨i,j,.inl eq⟩
  · exact .inl ⟨i,j,.inr (.inl eq)⟩
  · exact .inr (.inl ⟨i,eq⟩)
  · exact .inr (.inr ⟨i,j,eq⟩)
  · exact .inl ⟨i,j,.inr (.inr eq)⟩

theorem underNeg (related : Related e f (negCode a)) : Related e f a :=
  ⟨DistFresh.wfNegChild related.1,
    fun i free => related.2 i (RawTree.freeNeg free)⟩

theorem underImp (related : Related e f (atom 3 a d)) :
    Related e f a ∧ Related e f d :=
  let wf := DistFresh.wfImpChildren related.1
  ⟨⟨wf.1,fun i free => related.2 i (RawTree.freeImpLeft free)⟩,
    ⟨wf.2,fun i free => related.2 i (RawTree.freeImpRight free)⟩⟩

theorem underAll (same : Agree (atom 4 i a) e f)
    (left : Assignment.Change e i z u) (right : Assignment.Change f i z v) :
    Agree a u v := by
  intro j free x
  by_cases ji : j = i
  · subst j
    exact ⟨fun value => Diagonal.unique left.1 value ▸ right.1,
      fun value => Diagonal.unique right.1 value ▸ left.1⟩
  · exact (DistFresh.changeOutside left ji x).trans
      ((same j (RawTree.freeAll (Ne.symm ji) free) x).trans
        (DistFresh.changeOutside right ji x).symm)

private theorem eqConflict {i j : M} (same : Agree (atom 0 i j) e f)
    (yes : Free.Positive (names h) (chart selector) (atom 0 i j) e)
    (no : Free.Negative (names h) (chart selector) (atom 0 i j) f) : False := by
  have move := (SubstitutionEnv.equalityOfReads (D := names h) (W := chart selector)
    (same i (RawTree.freeEqLeft i j)) (same j (RawTree.freeEqRight j i))).1
  exact Free.exclude (move.mp yes) no

private theorem memConflict {i j : M} (same : Agree (atom 1 i j) e f)
    (yes : Free.Positive (names h) (chart selector) (atom 1 i j) e)
    (no : Free.Negative (names h) (chart selector) (atom 1 i j) f) : False := by
  have move := (SubstitutionEnv.membershipOfReads (D := names h) (W := chart selector)
    (same i (RawTree.freeMemLeft i j)) (same j (RawTree.freeMemRight j i))).1
  exact Free.exclude (move.mp yes) no

theorem cross (wf : WF c) (same : Agree c e f)
    (yes : Free.Positive (names h) (chart selector) c e)
    (no : Free.Negative (names h) (chart selector) c f) : False := by
  let R := fun c => ∀ e f, WF c → Agree c e f →
    ¬ (Free.Positive (names h) (chart selector) c e ∧
      Free.Negative (names h) (chart selector) c f)
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  have dp : Definable R := by
    unfold Definable R WF Agree
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply app₂ dw <;> definable
    · apply dp_imp
      · apply dp_all
        apply dp_imp
        · apply app₂ df
          · apply dt_pair <;> definable
          · exact dt_const _
        · apply dp_all
          apply dp_iff <;> apply Assignment.dpLookup <;> definable
      · apply dp_not
        apply dp_and
        · apply DistCode.positiveDef selector <;> definable
        · apply DistCode.negativeDef selector <;> definable
  suffices done : R c from done e f wf same ⟨yes,no⟩
  apply strong_induction_on c dp
  intro c ih e f wf same signed
  have boolean (nonleaf : ¬ Free.Leaf c) : False :=
    LivePaired.booleanCase (defined e f) (fun _ r => shape r)
      (fun _ r => underNeg r) (fun _ _ r => underImp r) ⟨wf,same⟩ nonleaf
      (fun d low related _ pos neg => ih d low e f related.1 related.2 ⟨pos,neg⟩)
      (fun d low related _ pos neg => ih d low f e related.1 related.2.symm ⟨pos,neg⟩)
      signed.1 signed.2
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,wfj⟩
  · exact eqConflict same signed.1 signed.2
  · exact memConflict same signed.1 signed.2
  · exact boolean (fun leaf => leaf.notNeg rfl)
  · exact boolean (fun leaf => leaf.notImp rfl)
  · obtain ⟨z,dz,_,v,nv,bad⟩ := Free.selectorCounter signed.2
    obtain ⟨u,nu⟩ := Choice.nextExists e i z
    have good := Free.positiveInstance signed.1 dz nu
    exact ih j (Choice.rightSmall 4 i j) u v wfj (underAll same nu.1 nv.1) ⟨good,bad⟩

theorem synchronized {p s u v : M} (cut : M)
    (left : Stable.Live (names h) (chart selector) p s)
    (right : Stable.Live (names h) (chart selector) u v) :
    ∃ t w, Free.Compatible p s cut e t ∧ Free.Compatible u v cut f w ∧
      ∀ c, lt c cut → WF c → Agree c e f → (bit t c ↔ bit w c) := by
  obtain ⟨t,w,ct,cw,agree⟩ := LivePaired.completeSigns (defined e f) cut left right
    (fun _ r => shape r) (fun _ r => underNeg r) (fun _ _ r => underImp r)
    (fun c _ related _ pos neg => cross related.1 related.2 pos neg)
    (fun c _ related _ pos neg => cross related.1 related.2.symm pos neg)
  exact ⟨t,w,ct,cw,fun c low wf same => agree c low ⟨wf,same⟩⟩

#print axioms underAll
#print axioms cross
#print axioms synchronized
end LTF.RULES.DistAgreement
