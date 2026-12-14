import LTF.TOP2.LanguageSourcePA
import LTF.TOP2.InterfacePA

/-!
# One PA evaluator for the eleven separation records

The original eight parameters are followed by the source payload q
and the inputs x, y in that order. The payload is the very same nested
pair of arity, syntax and original parameters used by SourcePA.code.
The first argument x is unused by the separation records.

When the raw relation on PA labels is the supplied edge, this formula
evaluates all assignments at once. It quantifies over the original
parameter values, which need not be standard. The only external list
is the fixed list of matrix expressions.
-/
namespace LTF.TOP2.LabelMatrices
open Laver.Arith LTF.A.Model
open LTF.L1.Rows (edge)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.E.FGConsumer (Names Query)
open LTF.G.UnitPA (pack)
open Interface.RawPA (raw reading)
open Interface (rawTableMatrices)
variable {M : Type} [Ops M] {n d : Nat}

/-- An existential block read in the order of the stored tail. -/
def bind : (d : Nat) → Form (11+d) → Form 11
  | 0, p => p
  | d+1, p => bind d (.ex p)

theorem sat_bind (σ : Fin 11 → M) (p : Form (11+d)) :
    sat σ (bind d p) ↔ ∃ v : Fin d → M, sat (join σ v) p := by
  induction d with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ d ih =>
    rw [bind,ih]
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨x,hx⟩ := (sat_ex ..).mp h
      exact ⟨ext x v,hx⟩
    · rintro ⟨v,h⟩
      exact ⟨fun i => v i.succ,(sat_ex ..).mpr ⟨v 0,h⟩⟩

def vector : {d : Nat} → (Fin d → Term n) → Term n
  | 0, _ => .num 0
  | d+1, v => pack (v 0) (vector (fun i : Fin d => v i.succ))

theorem val_vector (σ : Fin n → M) (v : Fin d → Term n) :
    val σ (vector v) = SourcePA.block (fun i => val σ (v i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let u := fun i : Fin d => v i.succ
    change pair (val σ (v 0)) (val σ (vector u)) =
      pair (val σ (v 0)) (SourcePA.block (fun i => val σ (u i)))
    rw [ih u]

def tailTerm (d : Nat) : Term (11+d) :=
  vector (fun i : Fin d => .var (slot (k := 11) i))

theorem val_tail (σ : Fin 11 → M) (v : Fin d → M) :
    val (join σ v) (tailTerm d) = SourcePA.block v := by
  rw [tailTerm,val_vector]
  apply congrArg (fun u : Fin d → M => SourcePA.block u)
  exact funext (join_slot σ v)

def inputs (ρ : Fin 8 → M) (q x y : M) : Fin 11 → M := ext y (ext x (ext q ρ))

/-- Move the original eight slots past q, x, y, retaining the entire
existentially bound parameter block. -/
private def shift : (d : Nat) → Fin (8+d) → Fin (11+d)
  | 0, i => param 3 i
  | d+1, i => Fin.cases 0 (fun j => (shift d j).succ) i

omit [Ops M] in
private theorem shifted (ρ : Fin 8 → M) (q x y : M) (v : Fin d → M) (i : Fin (8+d)) :
    join (inputs ρ q x y) v (shift d i) = join ρ v i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun k => v k.succ) j

def move (d : Nat) : Laver.Arith.Sub (8+(d+1)) (11+d) :=
  Fin.cases (.var (param d (0 : Fin 11))) (fun i => .var (shift d i))

theorem sat_move (ρ : Fin 8 → M) (q x y : M) (v : Fin d → M)
    (p : Form (8+(d+1))) :
    sat (join (inputs ρ q x y) v) (p.sub (move d)) ↔
      sat (ext y (join ρ v)) p := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact join_param (inputs ρ q x y) v 0
  · exact shifted ρ q x y v j

/-- The tail starts with the zero label and the bound b. -/
def pos (d i : Nat) : Fin (d+3) :=
  (Quotient.Compile.slot d i).succ.succ

def recover (d : Nat) (v : Fin (d+3) → M) := fun i => v (pos d i)

def place (d i : Nat) : Fin (8+((d+3)+1)) :=
  if i = 0 then 0 else (slot (k := 8) (pos d i)).succ

def bodyAt (a : I.Levels) (p : B.Fm) : Form (8+((span p+3)+1)) :=
  let d := span p
  .and (L1.Rows.rel ((d+3)+1) a.edge 0 (slot (k := 8) (1 : Fin (d+3))).succ)
    (L1.Top.interpret a ((d+3)+1) (place d) p)

private theorem sat_body (a : I.Levels) (ρ : Fin 8 → M) (p : B.Fm)
    (v : Fin (span p+3) → M) (y : M) :
    sat (ext y (join ρ v)) (bodyAt (raw a) p) ↔
      edge a ρ y (v 1) ∧ Holds (edge a ρ) (setAt (recover (span p) v) 0 y) p := by
  let d := span p
  let σ := ext y (join ρ v)
  have base : L1.Rows.env ((d+3)+1) σ = ρ := funext (join_param ρ v)
  have name (i : Nat) : σ (place d i) = setAt (recover d v) 0 y i := by
    by_cases h : i = 0
    · simp only [place,setAt,ite_eq_left h] <;> rfl
    · simp only [place,setAt,ite_eq_right h]
      exact join_slot ρ v (pos d i)
  rw [bodyAt,sat_and,L1.Rows.atRel ((d+3)+1),base]
  apply and_congr
  · change edge a ρ y (join ρ v (slot (k := 8) (1 : Fin (d+3)))) ↔ _
    rw [join_slot]
  · let η := setAt (recover d v) 0 y
    have linked (i : Nat) : (reading a ρ).link (σ (place d i)) (η i) := name i
    exact (reading a ρ).interpret (j := (d+3)+1) p σ (place d) η base linked

private def branch (a : I.Levels) (tag : Nat) (p : B.Fm) : Form 11 :=
  let m := span p + 3
  bind m (.and (.eq (.var (param m (2 : Fin 11))) (pack (.num m) (pack (.num tag) (tailTerm m))))
    ((bodyAt a p).sub (move m)))

private theorem sat_branch (a : I.Levels) (ρ : Fin 8 → M) (q x y : M)
    (tag : Nat) (p : B.Fm) :
    sat (inputs ρ q x y) (branch a tag p) ↔
      ∃ v : Fin (span p+3) → M,
        q = pair (num (span p+3)) (pair (num tag) (SourcePA.block v)) ∧
        sat (ext y (join ρ v)) (bodyAt a p) := by
  let m := span p + 3
  rw [branch,sat_bind]
  apply exists_congr
  intro v
  rw [sat_and,sat_move]
  refine and_congr ?_ Iff.rfl
  change (join (inputs ρ q x y) v (param m (2 : Fin 11)) =
    pair (num m) (pair (num tag) (val (join (inputs ρ q x y) v) (tailTerm m)))) ↔ _
  rw [join_param,val_tail] <;> rfl

/-- The list and its tags fix a single formula. Evaluation performs
no recursion on codes supplied by the PA environment. -/
def operationAt (a : I.Levels) (tag : B.Fm → Nat) : List B.Fm → Form 11
  | [] => .neg (.eq (.num 0) (.num 0))
  | p :: ps => .imp (.neg (branch a (tag p) p)) (operationAt a tag ps)

theorem sat_operationAt (a : I.Levels) (ρ : Fin 8 → M) (q x y : M)
    (tag : B.Fm → Nat) (ps : List B.Fm) :
    sat (inputs ρ q x y) (operationAt a tag ps) ↔
      ∃ p ∈ ps, ∃ v : Fin (span p+3) → M,
        q = pair (num (span p+3)) (pair (num (tag p)) (SourcePA.block v)) ∧
        sat (ext y (join ρ v)) (bodyAt a p) := by
  induction ps with
  | nil => simp [operationAt,sat,val]
  | cons p ps ih =>
    rw [operationAt,sat,sat,← Classical.or_iff_not_imp_left,sat_branch,ih]
    constructor
    · rintro (h | ⟨u,hu,h⟩)
      · exact ⟨p,.head _,h⟩
      · exact ⟨u,.tail _ hu,h⟩
    · rintro ⟨u,hu,h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl h
      · exact .inr ⟨u,hu,h⟩

/-- The unguarded case uses literal equality and all raw labels. -/
def operation (a : I.Levels) (tag : B.Fm → Nat) (ps : List B.Fm) : Form 11 :=
  operationAt (raw a) tag ps

theorem sat_operation (a : I.Levels) (ρ : Fin 8 → M) (q x y : M)
    (tag : B.Fm → Nat) (ps : List B.Fm) :
    sat (inputs ρ q x y) (operation a tag ps) ↔
      ∃ p ∈ ps, ∃ v : Fin (span p+3) → M,
        q = pair (num (span p+3)) (pair (num (tag p)) (SourcePA.block v)) ∧
        edge a ρ y (v 1) ∧ Holds (edge a ρ) (setAt (recover (span p) v) 0 y) p := by
  rw [operation,sat_operationAt]
  simp only [sat_body]

section Queries
open RecordCuts (query expression)
variable {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}
variable (N : Names D hp M)

/-- Only the relation symbol in the fixed syntax contributes to
the tag. All values in the environment are in the separate tail. -/
def tag (p : B.Fm) : Nat := LabelOperation.rawCode (expression N p)

def matrices (a : I.Levels) : Form 11 := operation a (tag N) rawTableMatrices

section Symbol
variable {V R' : Type} {T' : F.Trials R'} {c' : F.Cond}
  {D' : T'.Tasks} {hp' : T'.live c'} (U : Names D' hp' V)

omit [Ops M] in
private theorem compile_same (sym : N.op = U.op) (p : B.Fm) {m : Nat}
    (z : Fin m) (v : Nat → Fin m) :
    RecordCuts.compile N p z v = RecordCuts.compile U p z v := by
  induction p generalizing m with
  | eq i j => simp only [RecordCuts.compile,Names.equalAt,Names.memberAt,sym]
  | mem i j => simp only [RecordCuts.compile,Names.memberAt,sym]
  | neg p ih => rw [RecordCuts.compile,RecordCuts.compile,ih]
  | imp p q ih jh => rw [RecordCuts.compile,RecordCuts.compile,ih,jh]
  | all i p ih => rw [RecordCuts.compile,RecordCuts.compile,ih]

omit [Ops M] in
theorem same_matrices (sym : N.op = U.op) (a : I.Levels) :
    matrices N a = matrices U a := by
  have tags : tag N = tag U := by
    funext p
    unfold tag expression
    simp only [Names.memberAt,sym,compile_same N U sym]
  rw [matrices,matrices,tags]

end Symbol

private def named (p : B.Fm) (v : Fin (span p+3) → M) : Query M :=
  ⟨span p+3,expression N p,v⟩

omit [Ops M] in
private theorem restore (p : B.Fm) (v : Fin (span p+3) → M) (hz : v 0 = N.zero) :
    named N p v = query N p (recover (span p) v) (v 1) := by
  have h : v = F.Signs.push N.zero (F.Signs.push (v 1)
      (fun i : Fin (span p+1) => recover (span p) v i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    have e : Quotient.Compile.slot (span p) k.val = k :=
      Fin.ext (Quotient.Compile.atSlot (Nat.le_of_lt_succ k.isLt))
    change v k.succ.succ = v (Quotient.Compile.slot (span p) k.val).succ.succ
    rw [e]
  exact congrArg (fun u => (⟨span p+3,expression N p,u⟩ : Query M)) h

variable [IsPA M]

/-- Equality of payloads is enough even if two different source
matrices yield the same raw expression. -/
private theorem identify (rows : G.Rows N.mem) (p : B.Fm) (θ : Nat → M) (b y : M)
    (s : B.Fm) (v : Fin (span s+3) → M)
    (h : SourcePA.code id (query N p θ b) =
      pair (num (span s+3)) (pair (num (tag N s)) (SourcePA.block v))) :
    (N.mem y b ∧ Holds N.mem (setAt θ 0 y) p) ↔
      N.mem y (v 1) ∧ Holds N.mem (setAt (recover (span s) v) 0 y) s := by
  have eq : query N p θ b = named N s v :=
    SourcePA.code_inj (a := id) (g := query N p θ b) (h := named N s v)
      (fun {_ _} e => e) h
  let starts := fun g : Query M => ∃ i : Fin g.n, i.val = 0 ∧ g.tail i = N.zero
  have first : starts (query N p θ b) := ⟨(0 : Fin (span p+3)),rfl,rfl⟩
  have head : starts (named N s v) := eq ▸ first
  obtain ⟨i,hi,hz⟩ := head
  have e : i = (0 : Fin (span s+3)) := Fin.ext hi
  have zero : v 0 = N.zero := by
    rw [e] at hz
    exact hz
  have same := eq.trans (restore N s v zero)
  refine (RecordCuts.query_iff N rows p θ b N.zero y).symm.trans ?_
  rw [same]
  exact RecordCuts.query_iff N rows s (recover (span s) v) (v 1) N.zero y

/-- At an actual separation payload, the compiled operation reads
exactly the bound and the matrix on the original PA labels. -/
theorem sat_matrices (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (p : B.Fm) (listed : p ∈ rawTableMatrices)
    (θ : Nat → M) (b x y : M) :
    sat (inputs ρ (SourcePA.code id (query N p θ b)) x y) (matrices N a) ↔
      N.mem y b ∧ Holds N.mem (setAt θ 0 y) p := by
  rw [matrices,sat_operation]
  rw [← real]
  constructor
  · rintro ⟨s,_,v,h,rest⟩
    exact (identify N rows p θ b y s v h).mpr rest
  · intro h
    let v := (query N p θ b).tail
    exact ⟨p,listed,v,rfl,(identify N rows p θ b y p v rfl).mp h⟩

/-- The three bounds can themselves be arbitrary internal elements.
They sit between the arguments and the original eight slots. -/
private def underBounds : Laver.Arith.Sub 11 14 :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
    (fun i => .var (param 6 i))))

omit [IsPA M] in
private theorem sat_underBounds (ρ : Fin 8 → M) (Q X Y q x y : M) (f : Form 11) :
    sat (ext y (ext x (ext q (inputs ρ Y X Q)))) (f.sub underBounds) ↔
      sat (inputs ρ q x y) f := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ f)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun l => ?_) k <;> rfl

/-- A single table for all original parameters and all eleven
expressions. No projection to a finite edge is used. -/
theorem table (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (Q X Y : M) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair X Y))) ∧
      ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b x y : M),
        let q := SourcePA.code id (query N p θ b)
        bit t (pair q (pair x y)) ↔
          lt q Q ∧ lt x X ∧ lt y Y ∧ N.mem y b ∧ Holds N.mem (setAt θ 0 y) p := by
  obtain ⟨t,ht,get⟩ := LabelOperation.internal (inputs ρ Y X Q) (.var 0) (.var 1) (.var 2)
    ((matrices N a).sub underBounds)
  refine ⟨t,ht,?_⟩
  intro p hp θ b x y
  let q := SourcePA.code id (query N p θ b)
  have value := get q x y
  rw [sat_underBounds] at value
  exact value.trans (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (sat_matrices N a ρ rows real p hp θ b x y))))

/-- The stored names are chosen before the bounds, table, time and
both inputs. The original trial supplies the record observation.
Agreement with the schedule's own raw operation at these stored names
does not follow from the body evaluator. -/
theorem observed (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (tr : sat ρ LTF.D.Internal.Supply.trial5.lift.lift.lift) :
    ∃ Z : Query M → M, (∀ {g h}, Z g = Z h → g = h) ∧
      (∀ g, sat (ext (Z g) (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record)) ∧
      ∀ Q X Y : M, ∃ t, lt t (pow (num 2) (pair Q (pair X Y))) ∧
        ∀ k, sat (E.Coded.PAQuery.short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
        ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b x y : M),
          let g := query N p θ b
          let q := SourcePA.code id g
          sat (LabelPA.scene ρ q (Z g) t k x y)
            (LabelPA.read E.Coded.restriction.read LabelPA.operation) ↔
          lt q Q ∧ lt x X ∧ lt y Y ∧ N.mem y b ∧ Holds N.mem (setAt θ 0 y) p := by
  obtain ⟨Z,inj,old⟩ := SourcePA.names (id : M → M) (fun {_ _} e => e) ρ tr
  refine ⟨Z,inj,old,?_⟩
  intro Q X Y
  obtain ⟨t,ht,get⟩ := table N a ρ rows real Q X Y
  refine ⟨t,ht,?_⟩
  intro k hk p hp θ b x y
  let g := query N p θ b
  exact (LabelPA.bitAt ρ tr (SourcePA.code id g) (Z g) t k x y (old g) hk).trans
    (get p hp θ b x y)

end Queries

#print axioms sat_operationAt
#print axioms sat_operation
#print axioms same_matrices
#print axioms sat_matrices
#print axioms table
#print axioms observed
end LTF.TOP2.LabelMatrices
