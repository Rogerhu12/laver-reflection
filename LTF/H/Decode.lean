import LTF.H.Rows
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

end LTF.H
