import LTF.I.Adjacent
import LTF.I.Record
import LTF.A.Arithmetic

/-! Raw rows at the selected suffix. The two distinguished slots of a
binary formula are always followed by m,t,z,r,i,d,a,b. The trial and
the valuation list are never existentially reselected here. -/
namespace LTF.G.UnitPA
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal (skip)
open LTF.I (Query Levels consequence sat_skip)
open Laver.Arith.Term (var)

variable {M : Type} [Ops M] {n : Nat}

/-- Canonical choice from a possibly relational computation. -/
def first (p : Form (n+1)) : Form (n+1) :=
  .and p (.all (.imp (.lt (var 0) (var 1)) (.neg (skip p))))

theorem first_spec (p : Form (n+1)) (ρ : Fin n → M) (x : M) :
    sat (ext x ρ) (first p) ↔ sat (ext x ρ) p ∧
      ∀ y, lt y x → ¬ sat (ext y ρ) p := by
  simp only [first, sat_and, sat, val, sat_skip]
  <;> rfl

theorem unique_first [IsPA M] (p : Form (n+1)) (ρ : Fin n → M) (x y : M)
    (a : sat (ext x ρ) (first p)) (b : sat (ext y ρ) (first p)) : x = y := by
  rw [first_spec] at a b
  rcases lt_trichotomy x y with h|h|h
  · exact (b.2 x h a.1).elim
  · exact h
  · exact (a.2 y h b.1).elim

/-- Each label is a pair of its cell code and its payload. Bottom
numbers have cell code zero. A positive cell starts with its marker. -/
def pack (x y : Term n) : Term n :=
  .mul (.pow (.num 2) x) (.add (.mul (.num 2) y) (.num 1))

def beta (x : Term n) := pack (.num 0) x

def positive : Form 10 :=
  .ex (.ex (.eq (var 3) (pack (pack (var 2) (var 1)) (var 0))))

def numeric : Form 10 :=
  .ex (.ex (.and (.eq (var 2) (beta (var 1)))
    (.and (.eq (var 3) (beta (var 0))) (.lt (var 1) (var 0)))))

theorem positive_spec (ρ : Fin 8 → M) (p z : M) :
    sat (ext p (ext z ρ)) positive ↔ ∃ tail body, z = pair (pair p tail) body := by
  rw [positive, sat_ex]
  apply exists_congr
  intro tail
  rw [sat_ex]
  rfl

theorem numeric_spec (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) numeric ↔
      ∃ u v, y = pair (num 0) u ∧ z = pair (num 0) v ∧ lt u v := by
  simp only [numeric, sat_ex, sat_and]
  <;> rfl

theorem pair_head [IsPA M] {a b c d : M} (h : pair a b = pair c d) : a = c := by
  exact (pair_inj h).1

theorem positive_unique [IsPA M] (ρ : Fin 8 → M) (p q z : M)
    (h : sat (ext p (ext z ρ)) positive) (g : sat (ext q (ext z ρ)) positive) : p = q := by
  obtain ⟨_,_,a⟩ := (positive_spec ..).mp h
  obtain ⟨_,_,b⟩ := (positive_spec ..).mp g
  exact pair_head (pair_head (a.symm.trans b))

theorem not_numeric [IsPA M] (ρ : Fin 8 → M) (p y z : M)
    (h : sat (ext p (ext z ρ)) positive) : ¬ sat (ext y (ext z ρ)) numeric := by
  obtain ⟨tail,_,a⟩ := (positive_spec ..).mp h
  intro g
  obtain ⟨_,_,_,b,_⟩ := (numeric_spec ..).mp g
  have e : pair p tail = num 0 := pair_head (a.symm.trans b)
  have u := pair_pos p tail
  rw [e] at u
  exact lt_irrefl _ u

/-- The second argument of 'below' is a marker. Positions in the
four-place test are y,x,k,Z. -/
structure Data where
  path : Form 9
  below : Form 10
  history : Form 9
  fullAt : Form 10
  visit : Form 13
  start : Term 8

namespace Data
variable (d : Data)

/-- Keep the value in slot zero and insert a bound variable below it. -/
def swap : Laver.Arith.Sub 10 10 :=
  Fin.cases (var 1) (Fin.cases (var 0) (fun i => var i.succ.succ))

def old : Form 9 :=
  .ex (.and (skip (first d.path)) (d.below.sub swap))

def record : Form 9 :=
  .and d.history (.ex (.and (skip (first d.path)) positive))

def range : Form 10 :=
  .ex (.and (skip positive) ((d.below.sub swap).sub (Laver.Arith.Sub.shift 8).up.up))

def copy : Form 10 :=
  .and (skip d.old) (.eq (var 0) (var 1))

theorem swap_spec (ρ : Fin 8 → M) (p y : M) :
    sat (ext p (ext y ρ)) (d.below.sub swap) ↔ sat (ext y (ext p ρ)) d.below := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ d.below)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem old_spec (ρ : Fin 8 → M) (y : M) :
    sat (ext y ρ) d.old ↔
      ∃ p, sat (ext p ρ) (first d.path) ∧ sat (ext y (ext p ρ)) d.below := by
  simp only [old, sat_ex, sat_and, sat_skip, swap_spec]

theorem record_spec (ρ : Fin 8 → M) (z : M) :
    sat (ext z ρ) d.record ↔ sat (ext z ρ) d.history ∧
      ∃ p, sat (ext p ρ) (first d.path) ∧ sat (ext p (ext z ρ)) positive := by
  simp only [record, sat_and, sat_ex, sat_skip]

theorem copy_spec (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) d.copy ↔ sat (ext x ρ) d.old ∧ x = y := by
  rw [copy, sat_and, sat_skip]
  rfl

theorem range_spec (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) d.range ↔
      ∃ p, sat (ext p (ext z ρ)) positive ∧ sat (ext y (ext p ρ)) d.below := by
  rw [range, sat_ex]
  apply exists_congr
  intro p
  rw [sat_and, sat_skip, sat_sub, ← d.swap_spec ρ p y]
  apply and_congr Iff.rfl
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ (d.below.sub swap))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- Raw range for an arbitrary positive record uses its own marker.
It agrees with the old cut at the record selected for this query. -/
theorem range_old [IsPA M] (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext z ρ) d.record) :
    sat (ext y (ext z ρ)) d.range ↔ sat (ext y ρ) d.old := by
  obtain ⟨_,p,hp,hz⟩ := (d.record_spec ..).mp h
  rw [d.range_spec, d.old_spec]
  constructor
  · rintro ⟨q,hq,b⟩
    obtain rfl := positive_unique ρ p q z hz hq
    exact ⟨_,hp,b⟩
  · rintro ⟨q,hq,b⟩
    obtain rfl := unique_first d.path ρ p q hp hq
    exact ⟨_,hz,b⟩

def zero : Term 8 := beta (.num 0)

/-- A single answer time suffices. Other admissible times can also
be queried. Time is counted from the start of the original trial. -/
def clock (t : Term 8) : Form 9 :=
  .imp (.neg (.eq (var 0) t.lift))
    (.and (.lt t.lift (var 0))
      (.neg (.lt (Laver.Arith.next (var 5)) (Query.lastIndex (var 0) (.num 8)))))

def scope : Form 11 :=
  .and (clock d.start).lift.lift
    (.and (.eq (var 1) zero.lift.lift.lift) (skip (skip d.old)))

/-- Only the old domain check and the visit are tested by membership.
The guard is the input truth test, before the visit is taken. -/
def query : Query 8 where
  depth := .num 8
  len := Laver.Arith.next (var 4)
  record := d.record
  scope := d.scope
  low := .eq (var 0) (var 0)
  fullAt := d.fullAt
  inRange := .and (.eq (var 1) zero.lift.lift.lift.lift) (skip (skip d.range))
  gateAt := .eq (var 0) (var 0)
  guardAt := .eq (var 1) (var 1)
  oppositeAt := .neg (.eq (var 1) (var 1))
  readAt := .and (Form.and (.eq (var 1) zero.lift.lift.lift.lift)
    (skip (skip d.range))).lift d.visit

def args : Laver.Arith.Sub 12 10 :=
  Fin.cases (var 0) (Fin.cases zero.lift.lift
    (Fin.cases d.start.lift.lift (fun j => var j.succ)))

def edge : Form 10 := .imp (.neg numeric) (d.query.read.sub d.args)

def levels (lower upper : Form 9) (sim : Form 10) : Levels :=
  ⟨lower,upper,d.copy,d.edge,sim⟩

theorem scope_start (ρ : Fin 8 → M) (y : M) (h : sat (ext y ρ) d.old) :
    sat (ext y (ext (val ρ zero) (ext (val ρ d.start) ρ))) d.query.scope := by
  change sat _ d.scope
  rw [scope, sat_and, sat_lift, sat_lift, sat_and, sat_skip, sat_skip]
  refine ⟨?_,?_,h⟩
  · rw [clock, sat, sat, sat, val_lift]
    intro bad
    exact (bad rfl).elim
  · rw [sat, val_lift, val_lift, val_lift]
    rfl

theorem answer_domain (ρ : Fin 8 → M) (k x y z : M)
    (h : sat (ext y (ext x (ext k (ext z ρ)))) d.query.read) :
    sat (ext y (ext z ρ)) d.range := by
  rw [Query.read, sat_inst] at h
  have a := (sat_lift ..).mp ((sat_and ..).mp h).1
  exact (sat_skip ..).mp ((sat_skip ..).mp ((sat_and ..).mp a).2)

theorem apply_args (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) (d.query.read.sub d.args) ↔
      sat (ext y (ext (val ρ zero) (ext (val ρ d.start) (ext z ρ)))) d.query.read := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ d.query.read)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · change val (ext y (ext z ρ)) zero.lift.lift = val ρ zero
      rw [val_lift, val_lift]
    · refine Fin.cases ?_ (fun l => ?_) k
      · change val (ext y (ext z ρ)) d.start.lift.lift = val ρ d.start
        rw [val_lift, val_lift]
      · rfl

theorem insert (p : Form 11) (ρ : Fin 8 → M) (k x y z : M) :
    sat (ext y (ext x (ext k (ext z ρ)))) (Query.insertRecord p) ↔
      sat (ext y (ext x (ext k ρ))) p := by
  rw [Query.insertRecord, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) k <;> rfl

def replies : Form 9 :=
  .all (.all (.all (.imp (Query.insertRecord d.query.scope)
    (.iff d.query.read d.query.guard))))

/-- A stronger version of the row statement retains the history witness. -/
theorem same_record [IsPA M] (ρ : Fin 8 → M) (law : sat ρ d.query.law) :
    ∃ z, sat (ext z ρ) d.record ∧ sat (ext z ρ) d.replies ∧ ∀ y,
      (sat (ext y (ext z ρ)) d.edge ↔ ∃ x, sat (ext x (ext y ρ)) d.copy) := by
  rw [Query.law, sat_ex] at law
  obtain ⟨z,h⟩ := law
  obtain ⟨hz,all⟩ := (sat_and ..).mp h
  obtain ⟨_,p,_,hp⟩ := (d.record_spec ρ z).mp hz
  refine ⟨z,hz,all,fun y => ?_⟩
  rw [edge, sat, sat, d.apply_args]
  constructor
  · intro a
    have b := d.answer_domain ρ _ _ _ _ (a (not_numeric ρ p y z hp))
    exact ⟨y,(d.copy_spec ..).mpr ⟨(d.range_old ρ y z hz).mp b,rfl⟩⟩
  · rintro ⟨x,hx⟩ _
    obtain ⟨old,rfl⟩ := (d.copy_spec ..).mp hx
    have ok := (insert d.query.scope ρ (val ρ d.start) (val ρ zero) x z).mpr
      (d.scope_start ρ x old)
    have eq := all (val ρ d.start) (val ρ zero) x ok
    apply ((sat_iff ..).mp eq).mpr
    rw [Query.guard, sat_inst]
    exact Eq.refl _

/-- The in-range test follows from the selected record and the
independently computed input cut. No command conflicts are needed. -/
theorem domain (Γ : Context 8) : d.query.Domain Γ := by
  apply consequence
  intro M _ _ σ g
  let ρ : Fin 8 → M := fun i => σ (param 4 i)
  have e : σ = ext (σ 0) (ext (σ 1) (ext (σ 2) (ext (σ 3) ρ))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => ?_) k
        · rfl
        · refine Fin.cases ?_ (fun u => ?_) l <;> rfl
  have f : sat σ (Query.insertRecord d.query.scope) := g _ (.tail _ (.head _))
  have a : sat σ d.query.record.lift.lift.lift := g _ (.tail _ (.tail _ (.head _)))
  rw [e, insert] at f
  rw [e, sat_lift, sat_lift, sat_lift] at a
  change sat _ d.scope at f
  rw [scope, sat_and, sat_and, sat_skip, sat_skip, sat, val_lift, val_lift, val_lift] at f
  rw [e, Query.inputs, sat_and, insert, sat_and, sat_inst]
  refine ⟨?_,?_,?_⟩
  · exact Eq.refl _
  · change sat _ (.and (.eq (var 1) zero.lift.lift.lift.lift) (skip (skip d.range)))
    rw [sat_and, sat_skip, sat_skip, sat, val_lift, val_lift, val_lift, val_lift]
    exact ⟨f.2.1,(d.range_old ρ (σ 0) (σ 3) a).mpr f.2.2⟩
  · exact Eq.refl _

theorem decision (Γ : Context 8) : d.query.Decision Γ := by
  apply consequence
  intro M _ _ ρ _ h
  exact h

theorem reverse (Γ : Context 8) : d.query.Reverse Γ := by
  apply consequence
  intro M _ _ ρ _ h
  exact h (Eq.refl _)

private def atFront (k : Nat) (p : Form 10) (i j : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (var i) (Fin.cases (var j) (fun l => var (param k l))))

private theorem sat_front (k : Nat) (p : Form 10) (i j : Fin (8+k)) (σ : Fin (8+k) → M) :
    sat σ (atFront k p i j) ↔
      sat (ext (σ i) (ext (σ j) (fun l => σ (param k l)))) p := by
  rw [atFront, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ p)
  funext v
  refine Fin.cases ?_ (fun t => ?_) v
  · rfl
  · refine Fin.cases ?_ (fun u => ?_) t <;> rfl

/-- Interpret exactly the private substitutions used in Levels.unitRow. -/
theorem row_spec (lower upper : Form 9) (sim : Form 10) (ρ : Fin 8 → M) :
    sat ρ (d.levels lower upper sim).unitRow ↔
      ∃ z, ∀ y, sat (ext y (ext z ρ)) d.edge ↔ ∃ x, sat (ext x (ext y ρ)) d.copy := by
  change sat ρ (.ex (.all (.iff (atFront 2 d.edge 0 1)
      (.ex (atFront 3 d.copy 0 1))))) ↔ _
  simp only [sat_ex, sat, sat_iff, sat_front 2, sat_front 3]
  <;> rfl

def witnessed : Form 8 :=
  .ex (.and (.and d.record d.replies) (.all (.iff (atFront 2 d.edge 0 1) (.ex (atFront 3 d.copy 0 1)))))

theorem witness (Γ : Context 8) : Proof (d.query.law :: Γ) d.witnessed := by
  apply consequence
  intro M _ _ ρ ctx
  obtain ⟨z,hz,replies,eq⟩ := d.same_record ρ (ctx _ (.head _))
  rw [witnessed, sat_ex]
  refine ⟨z,(sat_and ..).mpr ⟨(sat_and ..).mpr ⟨hz,replies⟩,?_⟩⟩
  simp only [sat, sat_iff, sat_ex, sat_front 2, sat_front 3]
  exact eq

theorem unit (Γ : Context 8) (lower upper : Form 9) (sim : Form 10) :
    (d.levels lower upper sim).Unit (d.query.law :: Γ) := by
  apply consequence
  intro M _ _ ρ ctx
  obtain ⟨z,_,_,row⟩ := d.same_record ρ (ctx _ (.head _))
  exact (d.row_spec lower upper sim ρ).mpr ⟨z,row⟩

#check unit
#print axioms unit
#print axioms witness
#print axioms domain
#print axioms decision
#print axioms reverse
end Data
end LTF.G.UnitPA
