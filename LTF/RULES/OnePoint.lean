import LTF.RULES.RawSubst

/-! A definable one-point interpretation of the actual internal raw
syntax. Equality is true, membership is false, and every quantifier
ranges over the single point. This is a diagnostic interpretation for
bounded proof analysis, not the H6 reading and not a model of full ZF. -/
namespace LTF.RULES.OnePoint
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Diagonal (atom)
open LTF.LA2.Checker (WF Subst)
open RawTree RawAccess

variable {M : Type} [Ops M] [IsPA M]

def step : B.Raw.A :=
  RawTree.mux RawTree.nodeP.hd (.lit 1) (.lit 0)
    (.ite RawTree.firstP (.lit 1) (.lit 0) (.lit 1))
    (.ite RawTree.firstP (.lit 1) RawTree.secondP (.lit 1))
    RawTree.secondP

def Graph (c value : M) := RawFold.Graph step (num 0) c value
def Holds (c : M) := Graph c (num 1)

theorem graphDefined : Definable₂ (Graph (M := M)) :=
  RawFold.graphDef step (num 0)

theorem holdsDefined : Definable (Holds (M := M)) := by
  unfold Definable Holds
  exact app₂ graphDefined (dt_var 0) (dt_const (num 1))

theorem total (c : M) : ∃ value, Graph c value := by
  obtain ⟨value,run⟩ := RawRun.total (B.Raw.A.foldP (.lit 0) B.Raw.A.id step) c
  exact ⟨value,RawFold.Graph.fromRun
    (show Runs (.lit 0) c (num 0) from rfl)
    (show Runs B.Raw.A.id c c from rfl) run⟩

theorem unique {c u v : M} (left : Graph c u) (right : Graph c v) : u = v :=
  RawFold.Graph.unique left right

private theorem equalityValue {i j value : M} (h : Graph (atom 0 i j) value) :
    value = num 1 := by
  obtain ⟨a,b,u,v,_,_,_,_,run⟩ := RawFold.Graph.node h (atomNe 0 i j)
  exact runLit (mux0 (head (frameNode (num 0) (atom 0 i j) u v)) run)

private theorem membershipValue {i j value : M} (h : Graph (atom 1 i j) value) :
    value = num 0 := by
  obtain ⟨a,b,u,v,_,_,_,_,run⟩ := RawFold.Graph.node h (atomNe 1 i j)
  exact runLit (mux1 (head (frameNode (num 0) (atom 1 i j) u v)) run)

private theorem negativeValue {a value : M} (h : Graph (Choice.negCode a) value) :
    ∃ u, Graph a u ∧
      ((u = num 1 ∧ value = num 0) ∨ (u ≠ num 1 ∧ value = num 1)) := by
  obtain ⟨i,j,u,v,hi,_,gi,_,run⟩ := RawFold.Graph.node h (negNe a)
  rw [RawRun.unique hi (negLeft a)] at gi
  have rn := frameNode (num 0) (Choice.negCode a) u v
  have ru := frameFirst (num 0) (Choice.negCode a) u v
  rcases branch ru (show Runs (.lit 1) (frame (num 0) (Choice.negCode a) u v)
    (num 1) from rfl) (mux2 (head rn) run) with ⟨eq,out⟩ | ⟨ne,out⟩
  · exact ⟨u,gi,.inl ⟨eq,runLit out⟩⟩
  · exact ⟨u,gi,.inr ⟨ne,runLit out⟩⟩

private theorem implicationValue {a b value : M} (h : Graph (atom 3 a b) value) :
    ∃ u v, Graph a u ∧ Graph b v ∧
      ((u = num 1 ∧ value = v) ∨ (u ≠ num 1 ∧ value = num 1)) := by
  obtain ⟨i,j,u,v,hi,hj,gi,gj,run⟩ := RawFold.Graph.node h (atomNe 3 a b)
  rw [RawRun.unique hi (atomLeft 3 a b)] at gi
  rw [RawRun.unique hj (atomRight 3 a b)] at gj
  have rn := frameNode (num 0) (atom 3 a b) u v
  have ru := frameFirst (num 0) (atom 3 a b) u v
  have rv := frameSecond (num 0) (atom 3 a b) u v
  rcases branch ru (show Runs (.lit 1) (frame (num 0) (atom 3 a b) u v)
    (num 1) from rfl) (mux3 (head rn) run) with ⟨eq,out⟩ | ⟨ne,out⟩
  · exact ⟨u,v,gi,gj,.inl ⟨eq,RawRun.unique out rv⟩⟩
  · exact ⟨u,v,gi,gj,.inr ⟨ne,runLit out⟩⟩

private theorem universalValue {i a value : M} (h : Graph (atom 4 i a) value) :
    Graph a value := by
  obtain ⟨j,b,u,v,_,hb,_,gb,run⟩ := RawFold.Graph.node h (atomNe 4 i a)
  rw [RawRun.unique hb (atomRight 4 i a)] at gb
  have rn := frameNode (num 0) (atom 4 i a) u v
  have out := RawRun.unique (mux4 (head rn) run) (frameSecond (num 0) (atom 4 i a) u v)
  rw [out]
  exact gb

theorem equality (i j : M) : Holds (atom 0 i j) := by
  obtain ⟨value,h⟩ := total (atom 0 i j)
  rw [equalityValue h] at h
  exact h

theorem notMembership (i j : M) : ¬ Holds (atom 1 i j) :=
  fun h => oneNe (membershipValue h)

theorem negative (a : M) : Holds (Choice.negCode a) ↔ ¬ Holds a := by
  constructor
  · intro h good
    obtain ⟨u,gu,status⟩ := negativeValue h
    rcases status with ⟨_,bad⟩ | ⟨ne,_⟩
    · exact oneNe bad
    · exact ne (unique gu good)
  · intro no
    obtain ⟨value,h⟩ := total (Choice.negCode a)
    obtain ⟨u,gu,status⟩ := negativeValue h
    rcases status with ⟨eq,_⟩ | ⟨_,eq⟩
    · rw [eq] at gu
      exact (no gu).elim
    · rw [eq] at h
      exact h

theorem implication (a b : M) : Holds (atom 3 a b) ↔ (Holds a → Holds b) := by
  constructor
  · intro h good
    obtain ⟨u,v,gu,gv,status⟩ := implicationValue h
    rcases status with ⟨_,eq⟩ | ⟨ne,_⟩
    · rw [← eq] at gv
      exact gv
    · exact (ne (unique gu good)).elim
  · intro result
    obtain ⟨value,h⟩ := total (atom 3 a b)
    obtain ⟨u,v,gu,gv,status⟩ := implicationValue h
    rcases status with ⟨eq,out⟩ | ⟨_,out⟩
    · rw [eq] at gu
      have one := unique gv (result gu)
      rw [out,one] at h
      exact h
    · rw [out] at h
      exact h

theorem universal (i a : M) : Holds (atom 4 i a) ↔ Holds a := by
  constructor
  · exact universalValue
  · intro good
    obtain ⟨value,h⟩ := total (atom 4 i a)
    have eq := unique (universalValue h) good
    rw [eq] at h
    exact h

theorem mp {a b : M} (arrow : Holds (atom 3 a b)) (premise : Holds a) : Holds b :=
  (implication a b).mp arrow premise

theorem universalIntro (i : M) {a : M} (h : Holds a) : Holds (atom 4 i a) :=
  (universal i a).mpr h

/-- This is PA strong induction on an arbitrary internal formula code.
It uses the actual substitution execution; the capture test is unnecessary
in a one-point interpretation. -/
theorem substitution {x y a d : M} (wf : WF a) (run : Subst x y a d) :
    Holds a ↔ Holds d := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let ds := RawRec.runDef (M := M) B.Raw.subst
  let dh := graphDefined (M := M)
  let P := fun a => ∀ d, WF a → Subst x y a d → (Holds a ↔ Holds d)
  have defined : Definable P := by
    unfold Definable P WF Subst Holds
    repeat' first
      | apply app₂ dw
      | apply app₂ ds
      | apply app₂ dh
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_iff
      | apply dp_imp
      | apply dp_all
  suffices P a from this d wf run
  apply strong_induction_on a defined
  intro a ih d wf run
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := wfCases wf
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := substEq run
    exact ⟨fun _ => equality u v,fun _ => equality i j⟩
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := substMem run
    exact ⟨fun h => (notMembership i j h).elim,fun h => (notMembership u v h).elim⟩
  · subst a
    obtain ⟨u,su,rfl⟩ := substNeg run
    rw [negative,negative,ih i (Choice.negSmall i) u wi su]
  · subst a
    obtain ⟨u,v,su,sv,rfl⟩ := substImp run
    rw [implication,implication,
      ih i (Choice.leftSmall 3 i j) u wi su,
      ih j (Choice.rightSmall 3 i j) v wj sv]
  · subst a
    rcases substAll run with ⟨_,rfl⟩ | ⟨_,u,su,rfl⟩
    · rfl
    · rw [universal,universal,ih j (Choice.rightSmall 4 i j) u wj su]

#print axioms total
#print axioms negative
#print axioms implication
#print axioms universal
#print axioms substitution
end LTF.RULES.OnePoint
