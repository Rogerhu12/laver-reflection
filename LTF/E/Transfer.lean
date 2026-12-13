import LTF.E.Horizon

/-! Passing a finite simultaneous observation to a selected diagram.
The condition shared by a record query and a formula query also contains
the old history and the image link. Its finite witness may depend on the
query. The history name does not. -/

namespace LTF.E.Transfer
open Laver Laver.Columns

/-- A fixed formula and its parameters are incorporated in these tag
functions. Histories name a previously qualified two-input record. -/
structure Tags (V : Type) where
  history : V → Nat
  link : V → V → Nat
  read : V → V → V → Bool → Nat
  body : V → V → Bool → Nat

variable {V : Type} {t : Tags V} {pick : Nat → Prop} {alive : List Nat → Prop}
  {h : V → V} {A B : V → Prop} {z : V}

def Tags.batch (t : Tags V) (z x y u : V) (e f : Bool) : List Nat :=
  [t.history z, t.link x u, t.read z x y e, t.body u y f]

/-- The old record tag is chosen once. These totality hypotheses concern
the selected signs in the diagram only. -/
structure Chosen (t : Tags V) (pick : Nat → Prop) (h : V → V) (z : V) : Prop where
  history : pick (t.history z)
  link : ∀ x, pick (t.link x (h x))
  read : ∀ x y, pick (t.read z x y true) ∨ pick (t.read z x y false)
  body : ∀ u y, pick (t.body u y true) ∨ pick (t.body u y false)

def Common (pick : Nat → Prop) (alive : List Nat → Prop) : Prop :=
  ∀ l, (∀ i ∈ l, pick i) → alive l

theorem Chosen.together (c : Chosen t pick h z) (joint : Common pick alive)
    {x y : V} {e f : Bool} (a : pick (t.read z x y e)) (b : pick (t.body (h x) y f)) :
    alive (t.batch z x y (h x) e f) := by
  apply joint
  intro i hi
  simp only [Tags.batch, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact c.history
  · exact c.link x
  · exact a
  · exact b

/-- No assumption of totality for the finite tests. -/
theorem of_total {P Q : Bool → Prop} {D : Prop}
    (pt : P true ∨ P false) (qt : Q true ∨ Q false)
    (joint : ∀ e f, P e → Q f → ((D → e = f) ∧ (¬ D → e = false))) :
    P true ↔ D ∧ Q true := by
  constructor
  · intro a
    rcases qt with b | b
    · exact ⟨Classical.byContradiction (fun d => by cases (joint _ _ a b).2 d), b⟩
    · have t := joint _ _ a b
      by_cases d : D
      · cases t.1 d
      · cases t.2 d
  · rintro ⟨d,b⟩
    exact pt.resolve_right (fun a => by cases (joint _ _ a b).1 d)

/-- One simultaneous observation, with an actual segment long enough
for the two guarded tests. The formula evaluation is taken on the old
parameters and current inputs. No test of the record occurs in the fields. -/
structure Inspection where
  D : Type
  X : Type
  s : Nat
  H : Nat
  b : Nat
  r : Nat
  e : Nat
  g : Nat
  k : Nat
  B : Col
  M : Slots s (B H+1) D
  L : Slots s (B H+1) X
  d : Source D
  x : X
  y : X
  U : Col
  T : Nat → Col
  F : Col
  V : Col
  Z : Nat → Col
  segment : Horizon M b g d U T F V Z
  low : X → Col → Prop
  cut : X → Nat
  pre : Nat → X → X → Prop
  elig : D → Col → Prop
  full : D × X × X → Col → Prop
  cell : Test (M.prod (L.prod L)) r full
  form : Two (M.prod (L.prod L)) r
  rules : Guards M L b (r+3) e g elig low cut pre (form.guard cell)
  height : r+3 < H
  eval : Signs.Evaluation (rules.context.both (cell.interp (by omega)))
    (form.pair (by omega)) k
  budget : Signs.cost k + 1 + 1 ≤ g+2
  old : elig d.p d.O
  range : Source D → X → X → Prop
  inputs : range d x y → Inputs L low cut d U x y
  cells : range d x y → full (argsAt M L d x y (T 0 0)) (T 0)

namespace Inspection

variable (q : Inspection)

def inside := q.range q.d q.x q.y

def reading (sign : Bool) : Prop :=
  Read q.M q.L q.b (distance q.g)
    (if sign then (q.form.guard q.cell).pos else (q.form.guard q.cell).neg)
    q.d q.x q.y q.U

def response (sign : Bool) : Prop :=
  (q.inside ∧ q.reading sign) ∨ (¬ q.inside ∧ sign = false)

def evaluated (sign : Bool) : Prop :=
  (if sign then q.form.pos else q.form.neg)
    (argsAt q.M q.L q.d q.x q.y (q.T 0 0)) (q.T 0)

/-- The two finite answers must coincide whenever both have been observed.
Neither answer is postulated to be total in a single finite table. -/
theorem agree {a c : Bool} (i : q.inside) (ra : q.reading a) (fc : q.evaluated c) :
    a = c := by
  have cross := (q.form.guardRule q.cell q.height).cross q.eval.dual
  have hs := q.height
  cases a <;> cases c
  · rfl
  · exact False.elim (q.segment.query q.rules.flip q.old (q.inputs i)
      (q.cell.interp (by omega)) q.form.hp (by omega) q.budget
      cross.2 (q.cells i) ra fc)
  · exact False.elim (q.segment.query q.rules q.old (q.inputs i)
      (q.cell.interp (by omega)) q.form.hn (by omega) q.budget
      cross.1 (q.cells i) ra fc)
  · rfl

end Inspection

/-- Joint finite realization required from the schedule. The single
inspection decodes the old history, both domain bounds and the two local
tests. Its formula arguments use the same current synchronized step as
the linked input. -/
def Simultaneous (t : Tags V) (alive : List Nat → Prop) (h : V → V)
    (z : V) (A B : V → Prop) : Prop :=
  ∀ x y e f, alive (t.batch z x y (h x) e f) →
    ∃ q : Inspection, (A x ∧ B y ↔ q.inside) ∧ q.response e ∧ (q.inside → q.evaluated f)

variable {R : Type} {good : R → Prop} {edges : R → Nat} {holds : R → Nat → Prop}

/-- Definitional form of liveness of a finite list of tags. -/
def live (good : R → Prop) (edges : R → Nat) (holds : R → Nat → Prop) (l : List Nat) :=
  ∀ k, ∃ w, good w ∧ k+1 ≤ edges w ∧ ∀ a ∈ l, holds w a

/-- Interface for decoding a trial with the chosen history. The location
of the query depends on the trial and the two names, never on the signs.
Read and formula tags are interpreted separately. -/
structure Decode (good : R → Prop) (edges : R → Nat) (holds : R → Nat → Prop)
    (t : Tags V) (h : V → V) (z : V) (A B : V → Prop) where
  cost : V → V → Nat
  atQuery : R → V → V → Option Inspection
  ready : ∀ w x y e f, good w → cost x y + 1 ≤ edges w →
    holds w (t.history z) → holds w (t.link x (h x)) →
    holds w (t.read z x y e) → holds w (t.body (h x) y f) →
    ∃ q, atQuery w x y = some q
  bounds : ∀ {w x y q}, atQuery w x y = some q → (A x ∧ B y ↔ q.inside)
  read : ∀ {w x y q e}, atQuery w x y = some q →
    holds w (t.read z x y e) → q.response e
  formula : ∀ {w x y q f}, atQuery w x y = some q →
    holds w (t.link x (h x)) → holds w (t.body (h x) y f) → q.inside → q.evaluated f

theorem Decode.realize (a : Decode good edges holds t h z A B) :
    Simultaneous t (live good edges holds) h z A B := by
  intro x y e f l
  obtain ⟨w,gw,hw,batch⟩ := l (a.cost x y)
  have pair := batch (t.link x (h x)) (by simp [Tags.batch])
  have rd := batch (t.read z x y e) (by simp [Tags.batch])
  have fm := batch (t.body (h x) y f) (by simp [Tags.batch])
  obtain ⟨q,eq⟩ := a.ready w x y e f gw hw (batch _ (by simp [Tags.batch])) pair rd fm
  exact ⟨q,a.bounds eq,a.read eq rd,a.formula eq pair fm⟩

theorem compare (c : Chosen t pick h z) (joint : Common pick alive)
    (obs : Simultaneous t alive h z A B) :
    ∀ x y, pick (t.read z x y true) ↔ A x ∧ B y ∧ pick (t.body (h x) y true) := by
  intro x y
  rw [← and_assoc]
  apply of_total (P := fun e => pick (t.read z x y e)) (Q := fun f => pick (t.body (h x) y f))
    (c.read x y) (c.body (h x) y)
  intro e f a b
  obtain ⟨q,bounds,resp,ev⟩ := obs x y e f (c.together joint a b)
  rcases resp with ⟨i,r⟩ | ⟨d,ef⟩
  · exact ⟨fun _ => q.agree i r (ev i), fun no => False.elim (no (bounds.mpr i))⟩
  · exact ⟨fun p => False.elim (d (bounds.mp p)), fun _ => ef⟩

/-- A two-input record for an arbitrary formula. The history selection
precedes both universally quantified queries. -/
theorem record {C : V → Prop} {R : V → V → V → Prop} {φ : V → V → Prop}
    (joint : Common pick alive)
    (old : ∃ z, C z ∧ Chosen t pick h z ∧ Simultaneous t alive h z A B)
    (read : ∀ z x y, pick (t.read z x y true) ↔ R z x y)
    (body : ∀ u y, pick (t.body u y true) ↔ φ u y) :
    ∃ z, C z ∧ ∀ x y, R z x y ↔ A x ∧ B y ∧ φ (h x) y := by
  obtain ⟨z,c,chosen,obs⟩ := old
  refine ⟨z,c,fun x y => ?_⟩
  rw [← read, compare chosen joint obs, body]

/-- Restriction graph on the bounded raw domain. Use after the equality
predicate of the auxiliary structure has been identified. -/
theorem graph {C : V → Prop} {R : V → V → V → Prop}
    (joint : Common pick alive)
    (old : ∃ z, C z ∧ Chosen t pick h z ∧ Simultaneous t alive h z A B)
    (read : ∀ z x y, pick (t.read z x y true) ↔ R z x y)
    (eq : ∀ u y, pick (t.body u y true) ↔ y = u) :
    ∃ z, C z ∧ ∀ x y, R z x y ↔ A x ∧ B y ∧ y = h x :=
  record (φ := fun u y => y = u) joint old read eq

/-- Specialization with a dummy first input gives the bounded raw
comprehension required at adjacent levels. -/
theorem comprehension {r : V → V → Prop} {a x₀ : V} {ψ C : V → Prop}
    (joint : Common pick alive)
    (old : ∃ z, C z ∧ Chosen t pick h z ∧ Simultaneous t alive h z A B)
    (zero : A x₀)
    (member : ∀ z y, pick (t.read z x₀ y true) ↔ r y z)
    (body : ∀ u y, pick (t.body u y true) ↔ r y a ∧ ψ y) :
    ∃ z, C z ∧ ∀ y, r y z ↔ B y ∧ (r y a ∧ ψ y) := by
  obtain ⟨z,c,chosen,obs⟩ := old
  refine ⟨z,c,fun y => ?_⟩
  rw [← member, compare chosen joint obs, body, and_iff_right zero]

end LTF.E.Transfer
