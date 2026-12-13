import LTF.A.HenkinSchedule

/-!
# Coherent sequences and eventual derivability

Each element before taking the equality quotient is a family of terms
that eventually changes only by shifting to a fresh slot. A finite tuple
therefore has one stage after which every later instance is a raising of
that stage's instance. This lets the schedule decide all needed questions.
-/

namespace LTF.A.Model.Henkin
open Laver.Arith (Term Form Proof PA)
open LTF.A.Outer (ids compose form_id form_comp term_shift up_comp lift_plug)

def Ev (P : Nat → Prop) : Prop := ∃ k, ∀ i, k ≤ i → P i
variable {P Q : Nat → Prop} {n m k : Nat}

theorem Ev.always (h : ∀ i, P i) : Ev P := ⟨0,fun i _ => h i⟩

theorem Ev.mp (a : Ev P) (h : ∀ i, P i → Q i) : Ev Q := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,fun i hi => h i (hk i hi)⟩

theorem Ev.both (a : Ev P) (b : Ev Q) : Ev (fun i => P i ∧ Q i) := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  exact ⟨max k l,fun i hi => ⟨hk i (by omega),hl i (by omega)⟩⟩

theorem Ev.fin {R : Fin n → Nat → Prop} (h : ∀ j, Ev (R j)) :
    Ev (fun i => ∀ j, R j i) := by
  induction n with
  | zero => exact Ev.always fun _ i => Fin.elim0 i
  | succ n ih =>
    have a := ih (R := fun j => R j.succ) (fun j => h j.succ)
    exact ((h 0).both a).mp fun _ e j => Fin.cases e.1 e.2 j

structure Seq where
  t : (i : Nat) → Term i
  steady : Ev (fun i => t (i+1) = (t i).lift)

abbrev Family (n : Nat) := Fin n → Seq

def args (ρ : Family n) (i : Nat) : Map n i := fun j => (ρ j).t i
def put (x : Seq) (ρ : Family n) : Family (n+1) := Fin.cases x ρ

def Steady (ρ : Family n) (k : Nat) :=
  ∀ i, k ≤ i → args ρ (i+1) = compose (.shift i) (args ρ i)

theorem steady (ρ : Family n) : ∃ k, Steady ρ k := by
  have a : Ev (fun i => ∀ j : Fin n, (ρ j).t (i+1) = ((ρ j).t i).lift) :=
    Ev.fin (R := fun j i => (ρ j).t (i+1) = ((ρ j).t i).lift) (fun j => (ρ j).steady)
  obtain ⟨k,hk⟩ := a
  refine ⟨k,fun i hi => ?_⟩
  funext j
  rw [compose,term_shift]
  exact hk i hi j

variable {ρ : Family n} {p : Form 0}

theorem Steady.transport (h : Steady ρ m) (hk : m ≤ k) :
    args ρ k = compose (shiftTo m k) (args ρ m) := by
  induction hk with
  | refl =>
    rw [shiftTo_id]
    funext i
    exact (Outer.term_id _).symm
  | @step k hk ih =>
    rw [h k hk,ih,shiftTo_step hk]
    funext i
    exact Outer.term_comp _ _ _

def fresh (k : Nat) : Seq where
  t i := shiftTo (k+1) i 0
  steady := by
    refine ⟨k+1,fun i hi => ?_⟩
    dsimp only
    rw [shiftTo_step hi,compose,term_shift]

theorem Steady.fresh_args (h : Steady ρ m) (hk : m ≤ k) :
    args (put (fresh k) ρ) (k+1) = (args ρ k).up := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change shiftTo (k+1) (k+1) 0 = _
    rw [shiftTo_id]
    rfl
  · change args ρ (k+1) j = (args ρ k j).lift
    rw [h k hk,compose,term_shift]

theorem Steady.fresh_steady (h : Steady ρ m) (hk : m ≤ k) :
    Steady (put (fresh k) ρ) (k+1) := by
  intro i hi
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · change shiftTo (k+1) (i+1) 0 = _
    rw [shiftTo_step hi]
    rfl
  · exact congrFun (h i (by omega)) l

def EventuallyProved (p : Form 0) (ρ : Family n) (q : Form n) : Prop :=
  Ev (fun i => Proof (chain p i) (q.sub (args ρ i)))

theorem persists (h : Steady ρ k) {q : Form n}
    (e : Proof (chain p k) (q.sub (args ρ k))) : EventuallyProved p ρ q := by
  refine ⟨k, ?_⟩
  intro i hi
  induction hi with
  | refl => exact e
  | @step i hi ih =>
    have g := keep ih
    rw [Form.lift, form_comp, ← h _ hi] at g
    exact g

theorem universal_or_counter (p : Form 0) (ρ : Family n) (q : Form (n+1)) :
    EventuallyProved p ρ (.all q) ∨ ∃ x, EventuallyProved p (put x ρ) (.neg q) := by
  obtain ⟨m,hm⟩ := steady ρ
  obtain ⟨j,hj,e⟩ := scheduled (q.sub (args ρ m).up)
  rw [form_comp,up_comp,← hm.transport hj] at e
  by_cases h : Proof (chain p j) (.all (task j))
  · left
    rw [e] at h
    exact persists (k:=j) (q:=.all q) (fun i hi => hm i (by omega)) h
  · right
    have h' := witness h
    refine ⟨fresh j,persists (hm.fresh_steady hj) ?_⟩
    rw [Form.sub,hm.fresh_args hj,← e]
    exact h'

theorem put_lift (ρ : Family n) (x : Seq) (i : Nat) (q : Form n) :
    q.lift.sub (args (put x ρ) i) = q.sub (args ρ i) := by
  rw [Form.lift,form_comp]
  rfl

theorem put_inst (ρ : Family n) (x : Seq) (i : Nat) (q : Form (n+1)) :
    (q.sub (args ρ i).up).inst (x.t i) = q.sub (args (put x ρ) i) := by
  rw [Form.inst,form_comp]
  apply congrArg (fun s => q.sub s)
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  · exact lift_plug _ _

theorem prove_all {q : Form (n+1)} (h : EventuallyProved p ρ (.all q)) (x : Seq) :
    EventuallyProved p (put x ρ) q := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun i hi => ?_⟩
  have g := hk i hi
  dsimp only at g ⊢
  rw [Form.sub] at g
  rw [← put_inst]
  exact g.spec _

theorem decides (p : Form 0) (ρ : Family n) (q : Form n) :
    EventuallyProved p ρ q ∨ EventuallyProved p ρ (.neg q) := by
  rcases universal_or_counter p ρ q.lift with h | ⟨x,h⟩
  · left
    obtain ⟨k,hk⟩ := prove_all h (fresh 0)
    refine ⟨k, fun i hi => ?_⟩
    have g := hk i hi
    dsimp only at g
    rw [put_lift] at g
    exact g
  · right
    obtain ⟨k,hk⟩ := h
    refine ⟨k,fun i hi => ?_⟩
    have g := hk i hi
    dsimp only at g
    rw [Form.sub,put_lift] at g
    exact g

end LTF.A.Model.Henkin
