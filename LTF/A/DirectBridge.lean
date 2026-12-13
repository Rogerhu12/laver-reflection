import LTF.Integration.Compare
import LTF.A.TapeClosure
import LTF.A.TapeCert
import LTF.A.InstanceTotal

/-!
# Slot evaluation in arbitrary models

The independent builders use levels. The ambient calculus uses indices.
Keeping this conversion here lets the tape proof use the original builders.
-/
namespace LTF.A.Model.Sequence
open LaverReflection (T F N inc plus times power eqn less both arr no eitherF
  someF each someLt everyLt digit cons zeroCode succCode)

variable {M : Type} [Ops M] {n : Nat}

def V (e : Fin n → M) (x : T) := val e (x n)
def E (e : Fin n → M) (p : F) := sat e (p n)

theorem v_top (e : Fin n → M) (x : M) : V (ext x e) (LaverReflection.slot n) = x := by
  simp [V, LaverReflection.slot, val]

theorem v_old (e : Fin n → M) (x : M) {i : Nat} (h : i < n) :
    V (ext x e) (LaverReflection.slot i) = V e (LaverReflection.slot i) := by
  simp only [V, LaverReflection.slot, dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h), val]
  apply Eq.trans _ (ext_succ x e _)
  exact congrArg (ext x e) (Fin.ext (by simp; omega))

theorem v_num (e : Fin n → M) (k : Nat) : V e (N k) = num k := rfl
theorem v_inc (e : Fin n → M) (x : T) : V e (inc x) = S (V e x) := rfl
theorem v_plus (e : Fin n → M) (x y : T) : V e (plus x y) = add (V e x) (V e y) := rfl
theorem v_times (e : Fin n → M) (x y : T) : V e (times x y) = mul (V e x) (V e y) := rfl
theorem v_power (e : Fin n → M) (x y : T) : V e (power x y) = pow (V e x) (V e y) := rfl
theorem v_cons (e : Fin n → M) (x y : T) : V e (cons x y) = pair (V e x) (V e y) := rfl
theorem v_node (e : Fin n → M) (k : Nat) (x y : T) :
    V e (LaverReflection.node k x y) = node k (V e x) (V e y) := rfl
theorem v_tag (e : Fin n → M) (k : Nat) (xs : List T) :
    V e (LaverReflection.tag k xs) = tag k (xs.map (V e)) := by
  have step (ys : List T) :
      V e (ys.foldr cons (N 0)) = (ys.map (V e)).foldr pair (num 0) := by
    induction ys with
    | nil => rfl
    | cons a l ih => simp only [List.foldr, List.map, v_cons, ih]
  exact congrArg (pair (num k)) (step xs)

theorem e_eq (e : Fin n → M) (x y : T) : E e (eqn x y) ↔ V e x = V e y := Iff.rfl
theorem e_lt (e : Fin n → M) (x y : T) : E e (less x y) ↔ lt (V e x) (V e y) := Iff.rfl
theorem e_and (e : Fin n → M) (p q : F) : E e (both p q) ↔ E e p ∧ E e q :=
  sat_and ..
theorem e_imp (e : Fin n → M) (p q : F) : E e (arr p q) ↔ (E e p → E e q) := Iff.rfl
theorem e_not (e : Fin n → M) (p : F) : E e (no p) ↔ ¬ E e p := Iff.rfl
theorem e_or (e : Fin n → M) (p q : F) : E e (eitherF p q) ↔ E e p ∨ E e q :=
  ⟨fun h => Classical.byCases (fun hp => Or.inl hp) (fun np => Or.inr (h np)), fun h => Or.resolve_left h⟩
theorem e_some (e : Fin n → M) (p : T → F) :
    E e (someF p) ↔ ∃ x, E (ext x e) (p (LaverReflection.slot n)) := sat_ex ..
theorem e_each (e : Fin n → M) (p : T → F) :
    E e (each p) ↔ ∀ x, E (ext x e) (p (LaverReflection.slot n)) := Iff.rfl

/-- A term built at an earlier level keeps its value under all subsequent binders. -/
structure Stable (n : Nat) (t : T) : Prop where
  keep : ∀ {A : Type} [_o : Ops A] {m : Nat}, n ≤ m → ∀ (e : Fin m → A) (x : A),
    V (ext x e) t = V e t

theorem stable_slot {i : Nat} (h : i < n) : Stable n (LaverReflection.slot i) :=
  ⟨fun le e x => v_old e x (Nat.lt_of_lt_of_le h le)⟩

theorem stable_cons {x y : T} (h : Stable n x) (g : Stable n y) : Stable n (cons x y) := by
  constructor
  intro A o m le e a
  rw [v_cons, v_cons, h.keep le, g.keep le]

theorem stable_tag (k : Nat) {xs : List T} (h : ∀ x ∈ xs, Stable n x) :
    Stable n (LaverReflection.tag k xs) := by
  constructor
  intro A o m le e a
  rw [v_tag, v_tag, List.map_congr_left (g := V e) (fun x hx => (h x hx).keep le e a)]

theorem Stable.here {x : T} (h : Stable n x) (e : Fin n → M) (v : M) :
    V (ext v e) x = V e x := h.keep (Nat.le_refl n) e v

theorem Stable.up {x : T} (h : Stable n x) : Stable (n+1) x :=
  ⟨fun le => h.keep (Nat.le_trans (Nat.le_succ _) le)⟩

theorem e_digit (e : Fin n → M) {b c i v : T}
    (hb : Stable n b) (hc : Stable n c) (hi : Stable n i) (hv : Stable n v) :
    E e (digit b c i v) ↔ Read (V e b) (V e c) (V e i) (V e v) := by
  simp only [digit, someLt, e_and, e_some, e_eq, e_lt, v_inc, v_power, v_times, v_plus,
    v_top, v_old (M := M) _ _ (Nat.lt_succ_self n), hb.up.here, hb.here, hc.up.here, hc.here,
    hi.up.here, hi.here, hv.up.here, hv.here, Read]

def prior (b c i : T) : LaverReflection.Prior :=
  fun k xs => someLt i fun j => digit b c j (LaverReflection.tag k xs)

theorem e_prior (e : Fin n → M) {b c i : T} (k : Nat) (xs : List T)
    (hb : Stable n b) (hc : Stable n c) (hi : Stable n i)
    (hx : ∀ x ∈ xs, Stable n x) :
    E e (prior b c i k xs) ↔ Seen (V e b) (V e c) (V e i) (tag k (xs.map (V e))) := by
  have ht := stable_tag k hx
  simp only [prior, someLt, e_some, e_and, e_lt, v_top, hi.here,
    e_digit (M := M) _ hb.up hc.up (stable_slot (Nat.lt_succ_self n)) ht.up,
    hb.here, hc.here, ht.here, v_tag, Seen]

end LTF.A.Model.Sequence

/-! The concrete rule builder and its four branches at the row slot of a tape. -/
namespace LTF.A.Model.Sequence
open LaverReflection (T inc someF two three four row₂ row₃ row₄ dropRule lookup
  zeroCode succCode anyOf substRule)

variable {M : Type} [Ops M] {n : Nat}

theorem stable_inc {t : T} (h : Stable n t) : Stable n (inc t) := by
  constructor
  intro A o m le e a
  rw [v_inc, v_inc, h.keep le]

theorem st_nil : ∀ x ∈ ([] : List T), Stable n x := by simp

theorem st_more {x : T} {xs : List T} (h : Stable n x) (g : ∀ y ∈ xs, Stable n y) :
    ∀ y ∈ x :: xs, Stable n y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h'
  · exact h
  exact g y h'

scoped macro "level_ok" : tactic =>
  `(tactic| solve
    | repeat' first
      | exact Nat.lt_succ_self _
      | apply Nat.lt_succ_of_lt
      | apply LTF.A.Model.Sequence.stable_slot
      | apply LTF.A.Model.Sequence.stable_tag
      | apply LTF.A.Model.Sequence.stable_inc
      | apply LTF.A.Model.Sequence.stable_cons
      | apply LTF.A.Model.Sequence.st_more
      | exact LTF.A.Model.Sequence.st_nil
      | assumption
      | apply LTF.A.Model.Sequence.Stable.up)

abbrev stack (e : Fin n → M) (b l c i r : M) :=
  ext r (ext i (ext c (ext l (ext b e))))

theorem e_rule (e : Fin n → M) (b l c i r : M) :
    E (stack e b l c i r)
      (substRule (prior (LaverReflection.slot n) (LaverReflection.slot (n+2)) (LaverReflection.slot (n+3))) (LaverReflection.slot (n+4))) ↔
      Rule (Seen b c i) r := by
  rw [substRule, e_or, e_or, e_or, Rule]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  all_goals
    simp (disch := level_ok) only [stack, row₂, row₃, row₄, two, three, four,
      dropRule, lookup, zeroCode, succCode, anyOf, List.map, List.foldr, v_tag,
      e_some, e_and, e_or, e_eq, e_lt, e_not, e_prior,
      v_top, v_old, v_node, v_inc, v_cons, v_num, v_plus,
      not_true_eq_false, or_false, eq_self, Drop, NumRow, TermRow, MatrixRow, Same]
end LTF.A.Model.Sequence

/-! The existential tape builder is a definition of the closure predicate
even when its row argument is an arbitrary internal integer. -/
namespace LTF.A.Model.Sequence
open LaverReflection (T someF each three two someLt everyLt tape digit substRule formSigma
  instanceGraph trace)
variable {M : Type} [Ops M] {n : Nat}

def records (t : T) := someF fun d => tape substRule d t

theorem read_bound {b c i r : M} {P : Prop} :
    lt r b ∧ Read b c i r ∧ P ↔ Read b c i r ∧ P :=
  ⟨And.right, fun h => ⟨h.1.1,h⟩⟩

theorem e_tape (e : Fin n → M) {t : T} (ht : Stable n t) (s : LaverReflection.Rule) :
    E e (someF fun d => tape s d t) ↔
    (∃ d b l c, d = pair b (pair l c) ∧ lt (num 1) b ∧ lt c (pow b l) ∧
    (∃ i, lt i l ∧ S i = l ∧ Read b c i (V e t)) ∧
    (∀ i, lt i l → ∃ r, Read b c i r ∧ E (stack (ext d e) b l c i r)
      (s (prior (LaverReflection.slot (n+1)) (LaverReflection.slot (n+3))
        (LaverReflection.slot (n+4))) (LaverReflection.slot (n+5))))) := by
  have last (d b l c i : M) :
    E (ext i (ext c (ext l (ext b (ext d e)))))
      (digit (LaverReflection.slot (n+1)) (LaverReflection.slot (n+3)) (LaverReflection.slot (n+4)) t) ↔
      Read b c i (V e t) := by
    rw [e_digit _ (stable_slot (show n+1 < n+5 by omega))
      (stable_slot (show n+3 < n+5 by omega)) (stable_slot (show n+4 < n+5 by omega)) ht.up.up.up.up.up]
    simp (disch := omega) only [v_top, v_old, ht.up.up.up.up.here, ht.up.up.up.here,
      ht.up.up.here, ht.up.here, ht.here]
  have row (d b l c i r : M) :
    E (ext r (ext i (ext c (ext l (ext b (ext d e))))))
      (digit (LaverReflection.slot (n+1)) (LaverReflection.slot (n+3))
        (LaverReflection.slot (n+4)) (LaverReflection.slot (n+5))) ↔ Read b c i r := by
    rw [e_digit _ (stable_slot (show n+1 < n+6 by omega))
      (stable_slot (show n+3 < n+6 by omega)) (stable_slot (show n+4 < n+6 by omega))
      (stable_slot (show n+5 < n+6 by omega))]
    simp (disch := omega) only [v_top, v_old]
  simp (disch := omega) only [tape, two, three, someLt, everyLt, e_some, e_each,
    e_and, e_imp, last, row, e_eq, e_lt, v_inc, v_cons, v_num, v_power, v_top, v_old, stack, read_bound]
  rfl

theorem e_records (e : Fin n → M) {t : T} (ht : Stable n t) :
    E e (records t) ↔ Prov Rule (V e t) := by
  rw [records, e_tape e ht]
  simp only [e_rule]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    exact ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    exact ⟨pair b (pair l c),b,l,c,rfl,hb,hc,last,rows⟩

theorem prov_def : Definable (Prov (Rule (M := M))) := by
  have d : DP (fun e : Fin 1 → M => E e (records (LaverReflection.slot 0))) := by
    exact Cutoff.dp_sat (records (LaverReflection.slot 0) 1) (fun e : Fin 1 → M => e) (fun i => dt_var i)
  have he : (fun e : Fin 1 → M => E e (records (LaverReflection.slot 0))) =
      (fun e => Prov Rule (e 0)) := by
    funext e
    exact propext (e_records e (stable_slot (by decide : 0 < 1)))
  rw [he] at d
  exact d

def Instance (b a u : M) :=
  ∃ k p q, b = pair k p ∧ u = pair k q ∧ Prov Rule (tag 3 [a,k,p,q])

theorem e_inst (e : Fin n → M) {b a u : T}
    (hb : Stable n b) (ha : Stable n a) (hu : Stable n u) :
    E e (instanceGraph b a u) ↔ Instance (V e b) (V e a) (V e u) := by
  have t (s k p q : T) : trace substRule 3 [s,k,p,q] =
      records (LaverReflection.tag 3 [s,k,p,q]) := rfl
  have st : Stable (n+3) (LaverReflection.tag 3
      [a,LaverReflection.slot n,LaverReflection.slot (n+1),LaverReflection.slot (n+2)]) :=
    stable_tag _ (st_more ha.up.up.up (st_more (stable_slot (by omega))
      (st_more (stable_slot (by omega)) (st_more (stable_slot (by omega)) st_nil))))
  simp (disch := omega) only [instanceGraph, three, two, t, e_records (M := M) _ st, e_some,
    e_and, e_eq, v_tag, List.map, v_cons, v_top, v_old,
    hb.up.up.here, hb.up.here, hb.here, hu.up.up.here, hu.up.here, hu.here,
    ha.up.up.here, ha.up.here, ha.here, Instance]

theorem e_form (e : Fin n → M) {b a : T} (hb : Stable n b) (ha : Stable n a) :
    E e (formSigma b a) ↔ ∃ u, Instance (V e b) (V e a) u := by
  simp only [formSigma, e_some, e_inst (M := M) _ hb.up ha.up
    (stable_slot (Nat.lt_succ_self n)), hb.here, ha.here, v_top]

end LTF.A.Model.Sequence

/-!
# Forward comparison of substitution and formation

The syntax block, assignment and instance in the two graphs denote the
same three numbers. No decoding into an external syntax tree is used.
-/
namespace LTF.A
open Laver.Arith (Form Proof Term)
open LTF.I.Direct (implementation independent newRow newTape Formation Substitution)

namespace Model.Sequence
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem convert (e : Fin n → M) (b a u : Term n)
    (h : sat e (Outer.instanceGraph b a u)) :
    Instance (val e b) (val e a) (val e u) := by
  obtain ⟨_,_,_,k,p,q,hb,hu,hc⟩ := (sat_instanceGraph ..).mp h
  exact ⟨k,p,q,hb,hu,of_cert prov_def close hc⟩

omit [IsPA M] in
theorem drop_slot (e : Fin (n+1) → M) (p : Form n) :
    sat e p.lift ↔ sat (fun i => e i.succ) p := by
  rw [Form.lift, sat_sub]
  rfl

omit [IsPA M] in
theorem sat_newRow (e : Fin 7 → M) :
    sat e (independent.inst.sub newRow) ↔ Instance (e 6) (e 5) (e 3) := by
  rw [sat_sub]
  exact e_inst (fun i => val e (newRow i)) (stable_slot (by decide : 0 < 5)) (stable_slot (by decide : 1 < 5))
    (stable_slot (by decide : 3 < 5))

omit [IsPA M] in
theorem sat_newTape (e : Fin 4 → M) :
    sat e (independent.shape.sub newTape) ↔ ∃ u, Instance (e 3) (e 2) u := by
  rw [sat_sub]
  exact e_form (fun i => val e (newTape i)) (stable_slot (by decide : 0 < 3)) (stable_slot (by decide : 1 < 3))

/-- Generalize all variables before invoking completeness. -/
theorem derive {p : Form n}
    (h : ∀ (A : Type) [_o : Ops A] [_p : IsPA A] (e : Fin n → A), sat e p) :
    Proof [] p := by
  induction n with
  | zero => exact completeness (fun A _ _ => h A Fin.elim0)
  | succ n ih =>
    have t : Proof [] (.all p) := ih (p := .all p) (fun A _ _ e x => h A (ext x e))
    exact t.fresh

end Model.Sequence

namespace Direct
open Model Model.Sequence

/-- In slots 0 to 6 we have v, e, q, u, d, a, b. Both graphs use u. -/
theorem substitution : Substitution implementation independent := by
  apply derive
  intro M _ _ e
  simp only [sat, drop_slot, sat_newRow]
  intro _ h
  exact convert (fun i : Fin 5 => e i.succ.succ) (.var 4) (.var 3) (.var 1) h

/-- Only the tape variables change between the two tests for formation. -/
theorem formation : Formation implementation independent := by
  apply derive
  intro M _ _ e
  simp only [sat, drop_slot, sat_newTape]
  intro h
  have g : sat (fun i : Fin 3 => e i.succ) (Outer.shape (.var 2) (.var 1)) := h
  have total := sound (M := M) Outer.instance_total Fin.elim0
  simp only [Outer.TotalInstances, sat, sat_ex, sat_shape, sat_instanceGraph] at total
  obtain ⟨u,hu⟩ := total (e 3) (e 2) ((sat_shape ..).mp g)
  let ρ := ext (num 0) (ext (e 0) (ext (num 0) (ext u (fun i : Fin 3 => e i.succ))))
  have tr := sound substitution ρ
  simp only [sat, drop_slot, sat_newRow] at tr
  have use : sat (ext (num 0) (ext u (fun i : Fin 3 => e i.succ)))
      (Outer.instanceGraph (.var 4) (.var 3) (.var 1)) :=
    (sat_instanceGraph ..).mpr hu
  exact ⟨u,tr h use⟩

/-- The two forward slots are discharged in the original order of
`LTF.I.Direct.target_iff`. The other six arguments remain separate. -/
theorem target_iff_of_remaining
    (hf : Formation independent implementation)
    (hs : Substitution independent implementation)
    (hc : LTF.I.Direct.Recode independent implementation)
    (ht : LTF.I.Direct.ReadTruth independent implementation)
    (ic : LTF.I.Direct.Recode implementation independent)
    (it : LTF.I.Direct.ReadTruth implementation independent) :
    LTF.I.target ↔ Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  LTF.I.Direct.target_iff hf hs hc ht formation substitution ic it

end Direct
end LTF.A
