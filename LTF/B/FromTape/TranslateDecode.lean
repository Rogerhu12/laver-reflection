import LTF.B.FromTape.TranslateRows

namespace LTF.B.FromTape.Translate
open LTF.H (Seen Digit Prior)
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
private theorem m_no (e : Fin n → M) (p : F) :
    Meets e (no p) ↔ ¬ Meets e p := Iff.rfl
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by
    simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 9) fun j => digit (slot 6) (slot 8) j (tag k xs)

private theorem read_value (e : Fin 11 → M) :
    Meets e (valueRule references (slot 10)) ↔
      ∃ h t z f, V e (slot 10) = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧
        ValRow (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) h t z f := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, references, someLt, digit, m_ex, m_and,
    m_or, m_no, m_eq, m_lt]
  rfl

private theorem read_matrix (e : Fin 11 → M) :
    Meets e (matrixRule references (slot 10)) ↔
      ∃ h p f, V e (slot 10) = H.pack 1 [h,p,f] ∧
        MatRow (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) h p f := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, references, someLt, digit, m_ex,
    m_and, m_or, m_eq, m_lt]
  rfl

private theorem read_rule (e : Fin 11 → M) :
    Meets e (translationRule references (slot 10)) ↔
      Step (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) (V e (slot 10)) := by
  rw [translationRule, m_or, m_or, read_value, read_matrix]
  simp only [row₃, three, LaverReflection.two, references, someLt, digit, m_ex, m_and, m_or,
    m_eq, m_lt]
  rfl

/-- Preserve the actual row formula and all of its temporary fields.
The common environment contains the original code of the translation tape. -/
def Actual (B c l : M) :=
  ∃ σ : Fin 6 → M, ∀ i, lt i l → ∃ r, Digit B c i r ∧
    Meets (ext r (ext i (ext c (ext l (ext B σ))))) (translationRule references (slot 10))

/-- The original trace quantifies the tape. Expose its encoded number
and the last address, without dropping any range or length constraints. -/
def Full (u q : M) : Prop :=
  ∃ d B l c, d = pair B (pair l c) ∧ lt (num 1) B ∧ lt c (pow B l) ∧
    (∃ i, lt i l ∧ S i = l ∧ Digit B c i (H.pack 2 [num 0,u,q])) ∧ Checked B c l

theorem translate_iff (ρ : Fin 5 → M) :
    sat ρ I.Direct.independent.translate ↔ Full (ρ 1) (ρ 0) := by
  change Meets ρ (LaverReflection.translate (slot 3) (slot 4)) ↔ _
  simp only [LaverReflection.translate, trace, tape, three, LaverReflection.two, someLt, m_ex,
    m_and, m_lt, m_all, digit, m_eq, read_rule]
  constructor
  · rintro ⟨d,B,l,c,eq,base,bound,last,rows⟩
    refine ⟨d,B,l,c,eq,base,bound,last,?_⟩
    intro i hi
    obtain ⟨r,_,v,st⟩ := rows i hi
    exact ⟨r,v,st⟩
  · rintro ⟨d,B,l,c,eq,base,bound,last,rows⟩
    refine ⟨d,B,l,c,eq,base,bound,last,?_⟩
    intro i hi
    obtain ⟨r,v,st⟩ := rows i hi
    exact ⟨r,v.1,v,st⟩

theorem read_actual (e : Fin 5 → M) (h : sat e I.Direct.independent.translate) :
    ∃ B c l, Actual B c l ∧ Checked B c l ∧ Seen B c l 2 [num 0, e 1, e 0] := by
  obtain ⟨d,B,l,c,_,_,_,⟨i,hi,_,last⟩,rows⟩ := (translate_iff e).mp h
  refine ⟨B,c,l,⟨ext d e,?_⟩,rows,i,hi,last⟩
  intro j hj
  obtain ⟨r,v,st⟩ := rows j hj
  exact ⟨r,v,(read_rule _).mpr st⟩

theorem read (e : Fin 5 → M) (h : sat e I.Direct.independent.translate) :
    ∃ B c l, Checked B c l ∧ Seen B c l 2 [num 0, e 1, e 0] := by
  obtain ⟨B,c,l,_,check,root⟩ := read_actual e h
  exact ⟨B,c,l,check,root⟩

end LTF.B.FromTape.Translate
