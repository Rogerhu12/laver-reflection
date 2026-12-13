import LTF.H.Rows
import LTF.H.EvalRows
import LTF.A.HoldsCollection
import LTF.Integration.Compare

/-! # Reading the independent formula

Use the builders in the proof-side comparison module. The level numbers
below refer to the original context of size three. After the output,
two matrices and the witness count, level 7 is the tape code. Levels
8, 9 and 10 are its base, length and contents. Levels 11 and 12 name
the current address and the current row. -/

namespace LTF.H
open LTF.A.Model hiding slot
open LaverReflection hiding Prior node

variable {M : Type} [Ops M] {n : Nat}

private def V (e : Fin n → M) (t : T) := val e (t n)
private def Meets (e : Fin n → M) (p : F) := sat e (p n)

private theorem m_eq (e : Fin n → M) (x y : T) :
    Meets e (eqn x y) ↔ V e x = V e y := Iff.rfl
private theorem m_lt (e : Fin n → M) (x y : T) :
    Meets e (less x y) ↔ lt (V e x) (V e y) := Iff.rfl
private theorem m_and (e : Fin n → M) (p q : F) :
    Meets e (both p q) ↔ Meets e p ∧ Meets e q := sat_and ..
private theorem m_or (e : Fin n → M) (p q : F) :
    Meets e (eitherF p q) ↔ Meets e p ∨ Meets e q := by
  change (¬ Meets e p → Meets e q) ↔ _
  exact ⟨fun f => (Classical.em (Meets e p)).imp id f,
    fun h hn => h.resolve_left hn⟩
private theorem m_ex (e : Fin n → M) (p : T → F) :
    Meets e (someF p) ↔ ∃ x, Meets (ext x e) (p (slot n)) := sat_ex ..
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by
    simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private theorem m_any (e : Fin n → M) (ks : List Nat) (p : Nat → F) :
    Meets e (anyOf ks p) ↔ ∃ k ∈ ks, Meets e (p k) := by
  induction ks with
  | nil => simp [Meets, anyOf, no, eqn, sat]
  | cons k ks ih =>
    change Meets e (eitherF (p k) (anyOf ks p)) ↔ _
    rw [m_or, ih]
    simp

private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 11) fun j => digit (slot 8) (slot 10) j (tag k xs)

private theorem read_rule (e : Fin 13 → M) :
    Meets e (substRule references (slot 12)) ↔
      Step (Seen (V e (slot 8)) (V e (slot 10)) (V e (slot 11))) (V e (slot 12)) := by
  simp only [substRule, dropRule, row₂, row₃, row₄, lookup, references, two, three, four,
    someLt, digit, m_ex, m_and, m_or, m_any, m_eq, m_lt]
  rfl

private theorem read_tape (e : Fin 8 → M)
    (t : Meets e (tape substRule (slot 7) (tag 3 [slot 1, slot 4, slot 5, slot 6]))) :
    ∃ B c l, Checked B c l ∧ Seen B c l 3
      [V e (slot 1), V e (slot 4), V e (slot 5), V e (slot 6)] := by
  simp only [tape, three, two, someLt, m_ex, m_and, m_lt, m_all] at t
  obtain ⟨B,l,c,_,_,_,⟨i,hi,_,last⟩,rows⟩ := t
  refine ⟨B,c,l,?_,i,hi,?_⟩
  · intro j hj
    obtain ⟨r,_,read,st⟩ := rows j hj
    refine ⟨r,?_,(read_rule _).mp st⟩
    simp only [digit, someLt, m_ex, m_and, m_lt, m_eq] at read
    exact read
  · simp only [digit, someLt, m_ex, m_and, m_lt, m_eq] at last
    exact last

theorem read_shape (e : Fin 3 → M) (h : sat e I.Direct.independent.shape) :
    ∃ k p q B c l, e 2 = pair k p ∧ Checked B c l ∧ Seen B c l 3 [e 1,k,p,q] := by
  change Meets e (formSigma (slot 0) (slot 1)) at h
  simp only [formSigma, instanceGraph, trace, three, two, m_ex, m_and, m_eq] at h
  obtain ⟨u,k,p,q,hb,_,d,t⟩ := h
  obtain ⟨B,c,l,ok,root⟩ := read_tape _ t
  exact ⟨k,p,q,B,c,l,hb,ok,root⟩

/-- The translation slot is the last free variable. Removing it recovers
the four-slot substitution test, with the output still at level three. -/
private theorem inst_lift : I.Direct.independent.inst =
    (instanceGraph (slot 0) (slot 1) (slot 3) 4).lift := by rfl

theorem read_inst (e : Fin 5 → M) (h : sat e I.Direct.independent.inst) :
    ∃ k p q B c l, e 4 = pair k p ∧ e 1 = pair k q ∧
      Checked B c l ∧ Seen B c l 3 [e 3,k,p,q] := by
  rw [inst_lift, Laver.Arith.Form.lift, sat_sub] at h
  change Meets (fun i : Fin 4 => e i.succ) (instanceGraph (slot 0) (slot 1) (slot 3)) at h
  simp only [instanceGraph, trace, three, two, m_ex, m_and, m_eq] at h
  obtain ⟨k,p,q,hb,hu,d,t⟩ := h
  obtain ⟨B,c,l,ok,root⟩ := read_tape _ t
  exact ⟨k,p,q,B,c,l,hb,hu,ok,root⟩

/-! For evaluation, the tape starts at level 3. The base, length and
contents occupy levels 4, 5 and 6. The universal check introduces the
address and row at levels 7 and 8. -/

private theorem m_arr (e : Fin n → M) (p q : F) :
    Meets e (arr p q) ↔ (Meets e p → Meets e q) := Iff.rfl

private theorem m_iff (e : Fin n → M) (p q : F) :
    Meets e (iffF p q) ↔ (Meets e p ↔ Meets e q) := sat_iff ..

private def evalRefs (i : T) : LaverReflection.Prior := fun k xs =>
  someLt i fun j => digit (slot 4) (slot 6) j (tag k xs)

private theorem m_eval (e : Fin 9 → M) :
    Meets e (evalRule (evalRefs (slot 7)) (slot 8)) ↔ EvalStep (Seen (e 4) (e 2) (e 1)) (e 0) := by
  simp only [evalRule, dropRule, termEval, boundedEval, bitValue, row₂, row₃, lookup,
    evalRefs, two, three, four, someLt, digit, m_ex, m_and, m_or, m_eq, m_lt, m_all,
    m_arr, m_iff]
  rfl

private def rowsOf (rule : LaverReflection.Rule) : F := everyLt (slot 5) fun i =>
  someLt (slot 4) fun r => both (digit (slot 4) (slot 6) i r) (rule (evalRefs i) r)

private theorem m_rows (e : Fin 7 → M) :
    Meets e (rowsOf evalRule) ↔ ∀ i, lt i (e 1) →
      ∃ r, Digit (e 2) (e 0) i r ∧ EvalStep (Seen (e 2) (e 0) i) r := by
  simp only [rowsOf, m_all, someLt, m_ex, m_and, m_lt, digit, m_eq]
  change (∀ i, lt i (e 1) → ∃ r, lt r (e 2) ∧ Digit (e 2) (e 0) i r ∧
    Meets (ext r (ext i e)) (evalRule (evalRefs (slot 7)) (slot 8))) ↔ _
  constructor
  · intro h i hi
    obtain ⟨r,_,d,st⟩ := h i hi
    exact ⟨r,d,(m_eval (ext r (ext i e))).mp st⟩
  · intro h i hi
    obtain ⟨r,d,st⟩ := h i hi
    exact ⟨r,d.1,d,(m_eval (ext r (ext i e))).mpr st⟩

/-- Definability with a variable base and length, by the actual row check. -/
theorem dp_run {B c l : (Fin n → M) → M} (hB : DT B) (hc : DT c) (hl : DT l) :
    DP (fun e => Run (B e) (c e) (l e)) := by
  let f (e : Fin n → M) := ext (c e) (ext (l e) (ext (B e) (fun _ : Fin 4 => num 0)))
  let p := both (less (slot 6) (power (slot 4) (slot 5))) (rowsOf evalRule)
  have he : (fun e => Run (B e) (c e) (l e)) = (fun e => Meets (f e) p) := by
    funext e
    apply propext
    exact ((m_and (f e) (less (slot 6) (power (slot 4) (slot 5))) (rowsOf evalRule)).trans
      (and_congr (m_lt (f e) (slot 6) (power (slot 4) (slot 5))) (m_rows (f e)))).symm
  rw [he]
  apply Cutoff.dp_sat (p 7) f
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hc
  refine Fin.cases ?_ (fun k => ?_) j
  · exact hl
  refine Fin.cases ?_ (fun _ => ?_) k
  · exact hB
  · exact dt_const (num 0)

theorem run_def (B : M) : Definable₂ (Run B) :=
  dp_run (n := 2) (dt_const B) (dt_var 0) (dt_var 1)

private def finalRow : F := someLt (slot 5) fun i =>
  both (eqn (inc i) (slot 5)) (digit (slot 4) (slot 6) i (tag 3 [slot 0,slot 1]))

private theorem m_final (e : Fin 7 → M) :
    Meets e finalRow ↔ ∃ i, lt i (e 1) ∧ S i = e 1 ∧
      Digit (e 2) (e 0) i (pack 3 [e 6,e 5]) := by
  simp only [finalRow, someLt, m_ex, m_and, m_lt, m_eq, digit]
  rfl

private theorem m_trace_aux (e : Fin 3 → M) (rule : LaverReflection.Rule) :
    Meets e (trace rule 3 [slot 0,slot 1]) ↔
    ∃ d B l c : M, d = pair B (pair l c) ∧ lt (num 1) B ∧ lt c (pow B l) ∧
      Meets (ext c (ext l (ext B (ext d e)))) finalRow ∧
      Meets (ext c (ext l (ext B (ext d e)))) (rowsOf rule) := by
  simp only [trace, tape, three, two, m_ex, m_and, m_lt, m_eq]
  rfl

private theorem m_trace [IsPA M] (e : Fin 3 → M) :
    Meets e (trace evalRule 3 [slot 0,slot 1]) ↔ TraceEval (e 2) (e 1) := by
  refine (m_trace_aux e evalRule).trans ?_
  constructor
  · rintro ⟨d,B,l,c,_,hb,hc,last,ok⟩
    obtain ⟨i,_,hi,di⟩ := (m_final (ext c (ext l (ext B (ext d e))))).mp last
    change S i = l at hi
    subst l
    exact ⟨B,c,i,hb,⟨hc,(m_rows (ext c (ext (S i) (ext B (ext d e))))).mp ok⟩,di⟩
  · rintro ⟨B,c,i,hb,⟨hc,ok⟩,di⟩
    let d := pair B (pair (S i) c)
    let f := ext c (ext (S i) (ext B (ext d e)))
    exact ⟨d,B,S i,c,rfl,hb,hc,(m_final f).mpr ⟨i,lt_succ_self _,rfl,di⟩,(m_rows f).mpr ok⟩

theorem independent_truth [IsPA M] (e : Fin 3 → M) :
    sat e I.Direct.independent.truth ↔
      sat e I.Direct.independent.shape ∧ TraceEval (e 2) (e 1) := by
  change Meets e (truth (slot 0) (slot 1)) ↔ _
  exact (m_and e (formSigma (slot 0) (slot 1)) (trace evalRule 3 [slot 0,slot 1])).trans
    (and_congr Iff.rfl (m_trace e))

end LTF.H
