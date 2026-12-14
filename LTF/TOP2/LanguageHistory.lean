import LTF.TOP2.LanguageSourcePA
import LTF.TOP2.LabelInternal

/-!
# Register the old source in the existing schedule

Names.history is an independent choice. Replace just that field by
the positive equality tag comparing a proposed name to the packed
source. This gives a request for its unique name at every query.
Neither the body nor the answer of the record occurs in the request.

The table here reads the existing ternary relation at the designated
zero. The matrix evaluator has its own table. Equality of their
observations would require a further property of the trials.
-/
namespace LTF.TOP2.LabelHistory
open Laver.Arith LTF.A.Model
open LTF.E.FGConsumer (Names Query env3)
open LTF.E.Coded.PAQuery (pack descriptor input short)
open LTF.D.Internal.Supply (trial5)
open LTF.L1.Rows (edge)
variable {M R : Type} [Ops M] {T : F.Trials R} {c : F.Cond}
  {D : T.Tasks} {hp : T.live c}

/-- The old descriptor and the entire original parameter block. -/
def source (d : M) (g : Query M) : M :=
  pair d (SourcePA.code id g)

theorem source_inj [IsPA M] {d : M} {g h : Query M}
    (same : source d g = source d h) : g = h :=
  SourcePA.code_inj (a := id) (g := g) (h := h) (fun {_ _} e => e)
    (pair_inj same).2

variable (N : Names D hp M)

/-- A new history field for this same relation and schedule. -/
def register (d : M) : Names D hp M :=
  { N with history := fun g z =>
      N.tag (N.equalAt 0 1 2) (env3 N.zero z (source d g)) true }

theorem unchanged (d : M) :
    (register N d).schedule = N.schedule ∧
    (register N d).op = N.op ∧
    (register N d).zero = N.zero ∧
    (register N d).link = N.link ∧
    (register N d).h = N.h ∧
    (register N d).atom3 = N.atom3 ∧
    (register N d).diagram = N.diagram ∧
    (register N d).relation = N.relation ∧
    (register N d).mem = N.mem :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem picked (rows : G.Rows N.mem) (d : M) (g : Query M) (z : M) :
    D.picked c hp ((register N d).history g z) ↔ z = source d g :=
  N.equalAt_iff rows (env3 N.zero z (source d g)) 0 1 2 rfl

/-- The same decision task already on the schedule suffices.
A completed negative choice at any such stage would put both
signs of this equality in the selected diagram. -/
theorem request (rows : G.Rows N.mem) (d : M) (g : Query M) :
    D.request (p := c) [] (fun q =>
      (register N d).history g (source d g) ∈ q) := by
  let f := N.equalAt (0 : Fin 3) 1 2
  let σ := env3 N.zero (source d g) (source d g)
  have pos : N.schedule.selected hp f σ true :=
    (picked N rows d g (source d g)).mpr rfl
  obtain ⟨i,k,task⟩ := N.schedule.decide f σ
  refine ⟨i,k,?_⟩
  intro j le q stage pre
  obtain ⟨ready,done⟩ := task j le q stage pre
  refine ⟨ready,fun finish => ?_⟩
  rcases done finish with yes | no
  · exact yes
  · have eq := D.unique stage (D.graph c hp j)
    have neg : N.schedule.selected hp f σ false := ⟨j,eq ▸ no⟩
    exact (N.schedule.uniqueSign hp pos neg).elim

variable [IsPA M]

/-- The equality check is exactly the PA record test. The source
descriptor belongs to the checked trial in the original eight slots. -/
theorem history (rows : G.Rows N.mem) (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = pack u) (g : Query M) (z : M) :
    D.picked c hp ((register N (descriptor u)).history g z) ↔
      sat (ext z (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record) :=
  (picked N rows (descriptor u) g z).trans
    (LabelPA.fixed ρ trial (SourcePA.code id g) z).symm

theorem recordRequest (rows : G.Rows N.mem) (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = pack u) (g : Query M) :
    D.request (p := c) [] (fun q => ∃ z,
      sat (ext z (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record) ∧
      (register N (descriptor u)).history g z ∈ q) := by
  obtain ⟨i,k,task⟩ := request N rows (descriptor u) g
  refine ⟨i,k,?_⟩
  intro j le q stage pre
  obtain ⟨ready,done⟩ := task j le q stage pre
  exact ⟨ready,fun h => ⟨source (descriptor u) g,
    (LabelPA.fixed ρ trial (SourcePA.code id g) _).mpr rfl,done h⟩⟩

/-- Under the arguments y,x,q, slot 3 carries the descriptor.
The old edge itself is consulted at y and the packed name.
The middle argument is reserved for zero. -/
def operation (a : I.Levels) : Form 12 :=
  a.edge.sub (Fin.cases (.var 0)
    (Fin.cases (G.UnitPA.pack (.var 3) (.var 2)) (fun i => .var (param 4 i))))

omit [IsPA M] in
private theorem sat_operation (a : I.Levels) (ρ : Fin 8 → M) (d q x y : M) :
    sat (ext y (ext x (ext q (ext d ρ)))) (operation a) ↔
      edge a ρ y (pair d q) := by
  rw [operation,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ a.edge)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- Tabulate the actual raw operation on one internal box. This
uses no separation axiom and no assumption about a query body. -/
theorem table (a : I.Levels) (ρ : Fin 8 → M) (real : N.mem = edge a ρ) (d Q Y : M) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair (S N.zero) Y))) ∧
      ∀ (g : Query M) (y : M),
        bit t (pair (SourcePA.code id g) (pair N.zero y)) ↔
          lt (SourcePA.code id g) Q ∧ lt y Y ∧
            D.picked c hp (((register N d).tags g).read (source d g) N.zero y true) := by
  obtain ⟨t,ht,get⟩ := LabelOperation.internalAt (ext d ρ) Q (S N.zero) Y
    (operation a)
  refine ⟨t,ht,?_⟩
  intro g y
  let q := SourcePA.code id g
  have test := get q N.zero y
  rw [sat_operation] at test
  rw [and_iff_right (lt_succ_self N.zero),← real] at test
  exact test.trans (and_congr Iff.rfl (and_congr Iff.rfl
    (N.positive g (source d g) N.zero y).symm))

/-- Read the sign at the old name, on the original checked line and
in the original schedule. The table works for every query and input
inside the box. Time does not enter its construction. -/
theorem observed (a : I.Levels) (ρ : Fin 8 → M) (real : N.mem = edge a ρ)
    (tr : sat ρ trial5.lift.lift.lift) {u : E.Coded.Data M}
    (trial : ρ 3 = pack u) (Q Y : M) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair (S N.zero) Y))) ∧
      ∀ g : Query M, lt (SourcePA.code id g) Q → ∀ y, lt y Y →
        ∀ k, sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
          (sat (LabelPA.scene ρ (SourcePA.code id g) (source (descriptor u) g) t k N.zero y)
            (LabelPA.read E.Coded.restriction.read LabelPA.operation) ↔
           D.picked c hp ((N.tags g).read (source (descriptor u) g) N.zero y true)) := by
  obtain ⟨t,ht,get⟩ := table N a ρ real (descriptor u) Q Y
  refine ⟨t,ht,?_⟩
  intro g hq y hy k hk
  let z := source (descriptor u) g
  have old := (LabelPA.fixed ρ trial (SourcePA.code id g) z).mpr rfl
  have look := LabelPA.bitAt ρ tr (SourcePA.code id g) z t k N.zero y old hk
  exact look.trans ((get g y).trans
    ((and_iff_right hq).trans (and_iff_right hy)))

/-- The old record and its history tag are fixed before choosing
the box. On all sufficiently late runs the same history is present,
and both signs of the existing atom are read by this one table. -/
theorem selected (rows : G.Rows N.mem) (a : I.Levels) (ρ : Fin 8 → M)
    (real : N.mem = edge a ρ) (tr : sat ρ trial5.lift.lift.lift) :
    ∃ d : M,
      (∀ g : Query M,
        D.request (p := c) [] (fun q => ∃ z,
          sat (ext z (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record) ∧
          (register N d).history g z ∈ q) ∧
        D.picked c hp ((register N d).history g (source d g)) ∧
        ∀ z, D.picked c hp ((register N d).history g z) ↔
          sat (ext z (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record)) ∧
      ∀ Q Y : M, ∃ t : M, lt t (pow (num 2) (pair Q (pair (S N.zero) Y))) ∧
        ∀ g : Query M, lt (SourcePA.code id g) Q → ∀ y, lt y Y →
          F.Bounded.Stable (D.run c hp) (fun w =>
            T.holds w ((register N d).history g (source d g)) ∧
            ∀ k, sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
            ∀ i, T.holds w ((N.tags g).read (source d g) N.zero y i) →
              (sat (LabelPA.scene ρ (SourcePA.code id g) (source d g) t k N.zero y)
                (LabelPA.read E.Coded.restriction.read LabelPA.operation) ↔ i = true)) := by
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  let d := descriptor (input σ)
  have record (g : Query M) : D.picked c hp ((register N d).history g (source d g)) :=
    (picked N rows d g (source d g)).mpr rfl
  refine ⟨d,fun g => ⟨recordRequest N rows ρ trial g,record g,history N rows ρ trial g⟩,?_⟩
  intro Q Y
  obtain ⟨t,ht,read⟩ := observed N a ρ real tr trial Q Y
  refine ⟨t,ht,?_⟩
  intro g hq y hy
  let z := source d g
  obtain ⟨i,carry⟩ := D.stable (record g)
  obtain ⟨j,atRun⟩ := RecordSigns.settles N N.atom3 (env3 z N.zero y)
  refine ⟨max i j,?_⟩
  intro l hl w run
  refine ⟨carry l (Nat.le_trans (Nat.le_max_left _ _) hl) w run,?_⟩
  intro k hk b held
  have tag := (atRun l (Nat.le_trans (Nat.le_max_right _ _) hl) w run b).mp held
  have value := read g hq y hy k hk
  cases b with
  | true => exact ⟨fun _ => rfl,fun _ => value.mpr tag⟩
  | false =>
    constructor
    · intro yes
      have pos : N.diagram.mark N.atom3 (env3 z N.zero y) true := value.mp yes
      exact (N.diagram.clash (N.diagram.oppose pos) tag).elim
    · intro h
      cases h

#print axioms source_inj
#print axioms unchanged
#print axioms recordRequest
#print axioms table
#print axioms observed
#print axioms selected
end LTF.TOP2.LabelHistory
