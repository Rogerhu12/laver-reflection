import LTF.TOP2.LabelMatrices
import LTF.TOP2.LabelInternal

/-!
# A faithful payload for the eleven matrices, independent of a schedule

The query syntax below depends just on the numerical relation symbol.
A private interpretation of its constructor patterns proves that equal
payloads give the same separation test, even on an arbitrary relation.
This interpretation is used only to prove faithfulness of the encoding.
It does not select any signs in a diagram.
-/
namespace LTF.TOP2.LabelSyntax
open Laver.Arith LTF.A.Model
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.E.FGConsumer (Names Query)
open LTF.F.Signs (Raw push)
open LabelMatrices (inputs pos recover)
open Interface (rawTableMatrices)
variable {V M : Type} {m : Nat}

/-- The distinguished relation has the slots set, zero, element. -/
private def compile (op : Nat) : B.Fm → {m : Nat} → Fin m → (Nat → Fin m) → Raw m
  | .eq i j, _, z, v => .neg (.ex (.both (.atom op [0,z.succ,(v i).succ])
      (.neg (.atom op [0,z.succ,(v j).succ]))))
  | .mem i j, _, z, v => .atom op [v j,z,v i]
  | .neg p, _, z, v => .neg (compile op p z v)
  | .imp p q, _, z, v => .neg (.both (compile op p z v) (.neg (compile op q z v)))
  | .all i p, _, z, v =>
    .neg (.ex (.neg (compile op p z.succ (fun j => if j = i then 0 else (v j).succ))))

private def position (d i : Nat) : Fin (d+5) :=
  if i = 0 then ⟨1,by omega⟩ else (pos d i).succ.succ

def expression (op : Nat) (p : B.Fm) : Raw (span p+5) :=
  let d := span p
  .both (.atom op [⟨3,by omega⟩,⟨2,by omega⟩,⟨1,by omega⟩])
    (compile op p ⟨2,by omega⟩ (position d))

def tag (op : Nat) (p : B.Fm) : Nat := LabelOperation.rawCode (expression op p)

def named (op : Nat) (p : B.Fm) (v : Fin (span p+3) → V) : Query V :=
  ⟨span p+3,expression op p,v⟩

def query (op : Nat) (z : V) (p : B.Fm) (θ : Nat → V) (b : V) : Query V :=
  named op p (push z (push b (fun i : Fin (span p+1) => θ i)))

section Actual
variable {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}
variable (N : Names D hp V)

private theorem same (p : B.Fm) (z : Fin m) (v : Nat → Fin m) :
    compile N.op p z v = RecordCuts.compile N p z v := by
  induction p generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | neg p ih => rw [compile,RecordCuts.compile,ih]
  | imp p q ih jh => rw [compile,RecordCuts.compile,ih,jh]
  | all i p ih => rw [compile,RecordCuts.compile,ih] <;> rfl

theorem expression_eq (p : B.Fm) : expression N.op p = RecordCuts.expression N p := by
  simp only [expression,RecordCuts.expression,same N] <;> rfl

theorem query_eq (p : B.Fm) (θ : Nat → V) (b : V) :
    query N.op N.zero p θ b = RecordCuts.query N p θ b := by
  unfold query named RecordCuts.query
  rw [expression_eq]

theorem tag_eq : tag N.op = LabelMatrices.tag N := by
  funext p
  exact congrArg LabelOperation.rawCode (expression_eq N p)

end Actual

/- An existential in an equality test immediately binds a conjunction.
An existential introduced by a genuine universal binder always binds a
negation. Keeping these syntactic cases distinct is essential here. -/
private def conjunction : Raw m → Bool
  | .both _ _ => true
  | _ => false

private def different (ρ : Fin m → V) : Raw (m+1) → Prop
  | .both (.atom _ [_,_,x]) (.neg (.atom _ [_,_,y])) =>
    Fin.cases False (fun i => Fin.cases False (fun j => ρ i ≠ ρ j) y) x
  | _ => False

private def inspect (r : V → V → Prop) : {m : Nat} → Raw m → (Fin m → V) → Prop
  | _, .atom _ [y,_,x], ρ => r (ρ x) (ρ y)
  | _, .atom _ _, _ => False
  | _, .neg p, ρ => ¬ inspect r p ρ
  | _, .both p q, ρ => inspect r p ρ ∧ inspect r q ρ
  | _, .ex p, ρ =>
    if conjunction p then different ρ p else ∃ x, inspect r p (push x ρ)

private theorem inspect_compile (r : V → V → Prop) (op : Nat) (p : B.Fm)
    (z : Fin m) (v : Nat → Fin m) (ρ : Fin m → V) :
    inspect r (compile op p z v) ρ ↔ Holds r (ρ ∘ v) p := by
  induction p generalizing m with
  | eq i j =>
    change (¬ (ρ (v i) ≠ ρ (v j))) ↔ ρ (v i) = ρ (v j)
    exact ⟨fun h => Classical.byContradiction h,fun e ne => ne e⟩
  | mem i j => exact Iff.rfl
  | neg p ih => exact not_congr (ih z v ρ)
  | imp p q ih jh =>
    rw [compile,inspect,inspect,inspect,ih z v ρ,jh z v ρ,B.Fm.Holds]
    exact ⟨fun no a => Classical.byContradiction (fun b => no ⟨a,b⟩),
      fun f h => h.2 (f h.1)⟩
  | all i p ih =>
    let w := fun j : Nat => if j = i then (0 : Fin (m+1)) else (v j).succ
    change (¬ ∃ x, ¬ inspect r (compile op p z.succ w) (push x ρ)) ↔
      ∀ x, Holds r (setAt (ρ ∘ v) i x) p
    have test (x : V) :
        inspect r (compile op p z.succ w) (push x ρ) ↔ Holds r (setAt (ρ ∘ v) i x) p := by
      rw [ih z.succ w (push x ρ)]
      apply Iff.of_eq
      apply congrArg (fun u => Holds r u p)
      funext j
      by_cases h : j = i
      · simp only [Function.comp_apply,w,setAt,ite_eq_left h] <;> rfl
      · simp only [Function.comp_apply,w,setAt,ite_eq_right h] <;> rfl
    exact ⟨fun h x => (test x).mp (Classical.byContradiction (fun no => h ⟨x,no⟩)),
      fun h ⟨x,no⟩ => no ((test x).mpr (h x))⟩

private def result (r : V → V → Prop) (g : Query V) (x y : V) :=
  inspect r g.expr (g.args x y)

private theorem atTail (r : V → V → Prop) (op : Nat) (p : B.Fm)
    (v : Fin (span p+3) → V) (x y : V) :
    result r (named op p v) x y ↔
      r y (v 1) ∧ Holds r (setAt (recover (span p) v) 0 y) p := by
  let ρ := push x (push y v)
  let z : Fin (span p+5) := ⟨2,by omega⟩
  change (r y (v 1) ∧ inspect r (compile op p z (position (span p))) ρ) ↔ _
  rw [inspect_compile]
  have eq : ρ ∘ position (span p) = setAt (recover (span p) v) 0 y := by
    funext i
    by_cases h : i = 0
    · simp only [Function.comp_apply,position,setAt,ite_eq_left h] <;> rfl
    · simp only [Function.comp_apply,position,setAt,ite_eq_right h] <;> rfl
  rw [eq]

private theorem atQuery (r : V → V → Prop) (op : Nat) (z : V) (p : B.Fm)
    (θ : Nat → V) (b x y : V) :
    result r (query op z p θ b) x y ↔ r y b ∧ Holds r (setAt θ 0 y) p := by
  rw [query,atTail]
  refine and_congr Iff.rfl (B.Fm.holds_congr p ?_)
  intro i free
  have bound : i ≤ span p := by
    apply Nat.le_of_lt
    apply Nat.lt_of_not_ge
    intro h
    rw [B.ZFHelpers.above h] at free
    contradiction
  by_cases h : i = 0
  · simp only [setAt,ite_eq_left h]
  · simp only [setAt,ite_eq_right h]
    change θ (Quotient.Compile.slot (span p) i).val = θ i
    rw [Quotient.Compile.atSlot bound]

/-- The arithmetic formula has a fixed numerical symbol. It can be
formed without a schedule, a model or a chosen parameter assignment. -/
def evaluator (op : Nat) (a : I.Levels) : Form 11 :=
  LabelMatrices.operation a (tag op) rawTableMatrices

theorem evaluator_eq {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks}
    {hp : T.live c} (N : Names D hp V) (a : I.Levels) :
    evaluator N.op a = LabelMatrices.matrices N a := by
  rw [evaluator,LabelMatrices.matrices,tag_eq N]

open LTF.L1.Rows (edge)
variable [Ops M] [IsPA M]

private theorem agreement (r : M → M → Prop) (op : Nat) (z : M)
    (p : B.Fm) (θ : Nat → M) (b y : M) (s : B.Fm) (v : Fin (span s+3) → M)
    (h : SourcePA.code id (query op z p θ b) =
      pair (num (span s+3)) (pair (num (tag op s)) (SourcePA.block v))) :
    (r y b ∧ Holds r (setAt θ 0 y) p) ↔
      r y (v 1) ∧ Holds r (setAt (recover (span s) v) 0 y) s := by
  have eq : query op z p θ b = named op s v :=
    SourcePA.code_inj (a := id) (g := query op z p θ b) (h := named op s v)
      (fun {_ _} e => e) h
  refine (atQuery r op z p θ b z y).symm.trans ?_
  rw [eq]
  exact atTail r op s v z y

/-- Every one of the eleven raw separation predicates is evaluated
with the original eight parameters and the supplied, possibly
nonstandard, source arguments. No row-closure premise is used. -/
theorem sat_evaluator (op : Nat) (a : I.Levels) (ρ : Fin 8 → M) (z : M)
    (p : B.Fm) (listed : p ∈ rawTableMatrices) (θ : Nat → M) (b x y : M) :
    sat (inputs ρ (SourcePA.code id (query op z p θ b)) x y) (evaluator op a) ↔
      edge a ρ y b ∧ Holds (edge a ρ) (setAt θ 0 y) p := by
  rw [evaluator,LabelMatrices.sat_operation]
  constructor
  · rintro ⟨s,_,v,h,rest⟩
    exact (agreement (edge a ρ) op z p θ b y s v h).mpr rest
  · intro h
    let v := (query op z p θ b).tail
    exact ⟨p,listed,v,rfl,(agreement (edge a ρ) op z p θ b y p v rfl).mp h⟩

/-- The original source name and the original PA formula of the
record evaluator have exactly this semantics at the arithmetic edge.
The edge need not agree with the schedule's relation for this result. -/
theorem sat_matrices {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks}
    {hp : T.live c} (N : Names D hp M) (a : I.Levels) (ρ : Fin 8 → M)
    (p : B.Fm) (listed : p ∈ rawTableMatrices) (θ : Nat → M) (b x y : M) :
    sat (inputs ρ (SourcePA.code id (RecordCuts.query N p θ b)) x y)
        (LabelMatrices.matrices N a) ↔
      edge a ρ y b ∧ Holds (edge a ρ) (setAt θ 0 y) p := by
  rw [← evaluator_eq N,← query_eq N]
  exact sat_evaluator N.op a ρ N.zero p listed θ b x y

/-- One table for all parameter blocks, all matrix labels and all
inputs at three arbitrary internal bounds. It applies directly to
the packed PA record whenever its original time guard is available. -/
theorem lookup (op : Nat) (a : I.Levels) (ρ : Fin 8 → M) (Q X Y : M) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair X Y))) ∧
      ∀ z : M, ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b x y : M),
        let q := SourcePA.code id (query op z p θ b)
        bit t (pair q (pair x y)) ↔
          lt q Q ∧ lt x X ∧ lt y Y ∧ edge a ρ y b ∧
            Holds (edge a ρ) (setAt θ 0 y) p := by
  obtain ⟨t,ht,get⟩ := LabelOperation.internalAt ρ Q X Y (evaluator op a)
  refine ⟨t,ht,?_⟩
  intro z p hp θ b x y
  let q := SourcePA.code id (query op z p θ b)
  exact (get q x y).trans (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (sat_evaluator op a ρ z p hp θ b x y))))

/-- This is the observation on the supplied trial. The name is
unpacked by the PA reader before the arithmetic matrix is read. -/
theorem observed (op : Nat) (a : I.Levels) (ρ : Fin 8 → M)
    (tr : sat ρ LTF.D.Internal.Supply.trial5.lift.lift.lift) (Q X Y : M) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair X Y))) ∧
      ∀ k, sat (E.Coded.PAQuery.short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
      ∀ z : M, ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b x y Z : M),
        let q := SourcePA.code id (query op z p θ b)
        sat (ext Z (ext q ρ)) (LabelPA.name E.Coded.record) →
        (sat (LabelPA.scene ρ q Z t k x y)
          (LabelPA.read E.Coded.restriction.read LabelPA.operation) ↔
          lt q Q ∧ lt x X ∧ lt y Y ∧ edge a ρ y b ∧
            Holds (edge a ρ) (setAt θ 0 y) p) := by
  obtain ⟨t,ht,get⟩ := lookup op a ρ Q X Y
  refine ⟨t,ht,?_⟩
  intro k hk z p hp θ b x y Z
  let q := SourcePA.code id (query op z p θ b)
  change sat (ext Z (ext q ρ)) (LabelPA.name E.Coded.record) → _
  intro old
  exact (LabelPA.bitAt ρ tr q Z t k x y old hk).trans (get z p hp θ b x y)

#print axioms expression_eq
#print axioms query_eq
#print axioms evaluator_eq
#print axioms sat_evaluator
#print axioms sat_matrices
#print axioms lookup
#print axioms observed
end LTF.TOP2.LabelSyntax
