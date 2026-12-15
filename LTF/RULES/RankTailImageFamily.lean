import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailResponsePatch
import LTF.RULES.RankTailRelativeResponse
import LTF.RULES.Definable3

/-! Actual finite images of a response family. Each image table
retains one original family member and one real finite key reading.
No logical validity of the transformed table is assumed. -/
namespace LTF.RULES.RankTail.EvaluationImage
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop} {Eval : M → M → M → Prop}
variable {h r seedP seedS z cut smaller table k old requested : M}

def Exact (h : M) (Eval : M → M → M → Prop) (z cut table : M) :=
  ∀ c e, WF c → Assignment.Admissible (names h) e →
    lt (pair c e) cut → (Eval z c e ↔ mark table c e)

theorem exactDefined (h : M) (defined : Definable₃ Eval) :
    Definable₃ (Exact h Eval) := by
  unfold Definable₃ Exact
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ NormImages.wfDefined (dt_var 1))
    (dp_imp (SelfInner.admittedDef (dt_const h) (dt_var 0))
      (dp_imp (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 3))
        (dp_iff (app₃ defined (dt_var 2) (dt_var 1) (dt_var 0))
          (dp_mark (dt_var 4) (dt_var 1) (dt_var 0)))))

theorem Exact.restrict (source : Exact h Eval z cut table) (below : le smaller cut) :
    Exact h Eval z smaller table :=
  fun c e wf typed point => source c e wf typed (lt_of_lt_of_le point below)

/-- An internally finite table is constructed for the transformed
WF/admitted queries. Its other bits impose no semantic conditions. -/
theorem encode (defined : Definable₃ Eval) (h z cut : M) :
    ∃ table, lt table (pow (num 2) cut) ∧ Exact h Eval z cut table := by
  let P := fun index : M => ∃ c e, index = pair c e ∧ WF c ∧
    Assignment.Admissible (names h) e ∧ lt index cut ∧ Eval z c e
  have dp : Definable P := by
    unfold Definable P
    repeat' first
      | apply app₃ defined
      | apply app₁ NormImages.wfDefined
      | apply SelfInner.admittedDef
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_ex
  obtain ⟨table,small,records⟩ := Coded.boundedCode dp cut
    (by intro index hit; obtain ⟨c,e,_,_,_,bounded,_⟩ := hit; exact bounded)
  refine ⟨table,small,?_⟩
  intro c e wf typed point
  constructor
  · intro yes
    exact (records (pair c e)).mpr ⟨c,e,rfl,wf,typed,point,yes⟩
  · intro marked
    obtain ⟨d,f,equal,_,_,_,yes⟩ := (records (pair c e)).mp marked
    obtain ⟨rfl,rfl⟩ := pair_inj equal
    exact yes

def Family (h : M) (F : M → M → Prop) (Eval : M → M → M → Prop)
    (cut table : M) :=
  ∃ original z, F cut original ∧
    Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e) z cut original ∧
    Exact h Eval z cut table

theorem familyDefined (h : M) (family : Definable₂ F) (defined : Definable₃ Eval) :
    Definable₂ (Family h F Eval) := by
  unfold Definable₂ Family
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ family (dt_var 2) (dt_var 1))
    (dp_and
      (app₃ (exactDefined h Coded.readUniform) (dt_var 0) (dt_var 2) (dt_var 1))
      (app₃ (exactDefined h defined) (dt_var 0) (dt_var 2) (dt_var 3)))

theorem Family.restrict
    (closed : ExtendibleTables.Closed F)
    (source : Family h F Eval cut table) (below : le smaller cut) :
    Family h F Eval smaller table := by
  obtain ⟨original,z,good,before,after⟩ := source
  exact ⟨original,z,closed below good,before.restrict below,after.restrict below⟩

theorem familyClosed (closed : ExtendibleTables.Closed F) :
    ExtendibleTables.Closed (Family h F Eval) :=
  fun small source => Family.restrict closed source small

/-- The old code and image code are both obtained from the same
actual atomic response. No independent old reading is supplied. -/
theorem inhabited
    (defined : Definable₃ Eval)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (every : ∀ cut, ∃ table, F cut table)
    (cut : M) : ∃ table, Family h F Eval cut table := by
  obtain ⟨original,good⟩ := every cut
  have response := actual cut original good
  obtain ⟨p,s,u,v,source,keep,left,right,joint⟩ := response.1
  obtain ⟨keyBound,keys⟩ := Key.pointBound cut
  obtain ⟨z,_,_,matching⟩ :=
    Coded.encodeAtBound keys joint response.2.tableAtoms
  obtain ⟨table,_,image⟩ := encode defined h z cut
  exact ⟨table,original,z,good,matching,image⟩

theorem complete
    (family : Definable₂ F) (defined : Definable₃ Eval)
    (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (every : ∀ cut, ∃ table, F cut table)
    (cut : M) :
    ∃ table, Family h F Eval cut table ∧
      ExtendibleTables.Extendible (Family h F Eval) cut table :=
  ExtendibleTables.complete (familyDefined h family defined)
    (familyClosed (h := h) (F := F) (Eval := Eval) closed) (inhabited defined actual every) cut

/-- A finite image history is lifted to a genuinely extendible old
history. The original family remains fixed, including every pinned
graph, support projection, own response and negative-safety field. -/
theorem lift
    (family : Definable₂ F) (defined : Definable₃ Eval)
    (closed : ExtendibleTables.Closed F)
    (stable : ExtendibleTables.Extendible (Family h F Eval) k old)
    (requested : M) :
    ∃ cut original z,
      le requested cut ∧ le k cut ∧ F cut original ∧
      ExtendibleTables.Extendible F cut original ∧
      Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e) z cut original ∧
      Exact h Eval z k old := by
  let Q := fun cut original : M => ∃ z, F cut original ∧
    Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e) z cut original ∧
    Exact h Eval z k old
  have dq : Definable₂ Q := by
    unfold Definable₂ Q
    apply dp_ex
    exact dp_and (app₂ family (dt_var 1) (dt_var 2))
      (dp_and
        (app₃ (exactDefined h Coded.readUniform) (dt_var 0) (dt_var 1) (dt_var 2))
        (app₃ (exactDefined h defined) (dt_var 0) (dt_const k) (dt_const old)))
  have cq : ExtendibleTables.Closed Q := by
    intro small big original below good
    obtain ⟨z,source,before,after⟩ := good
    exact ⟨z,closed below source,before.restrict below,after⟩
  have nonempty (cut : M) : ∃ original, Q cut original := by
    obtain ⟨table,image,history⟩ :=
      stable (add k cut) (le_add_right k cut)
    obtain ⟨original,z,source,before,after⟩ := image
    refine ⟨original,z,closed (le_add_left k cut) source,
      before.restrict (le_add_left k cut),?_⟩
    intro c e wf typed small
    exact (after c e wf typed
      (lt_of_lt_of_le small (le_add_right k cut))).trans
      (history (pair c e) small).symm
  let cut := add k requested
  obtain ⟨original,good,continued⟩ :=
    ExtendibleTables.complete dq cq nonempty cut
  obtain ⟨z,source,before,after⟩ := good
  have oldStable : ExtendibleTables.Extendible F cut original :=
    continued.map (fun _ _ result => by
      obtain ⟨_,source,_,_⟩ := result
      exact source)
  exact ⟨cut,original,z,le_add_left k requested,le_add_right k requested,
    source,oldStable,before,after⟩

#print axioms exactDefined
#print axioms encode
#print axioms familyDefined
#print axioms inhabited
#print axioms complete
#print axioms lift
end LTF.RULES.RankTail.EvaluationImage
