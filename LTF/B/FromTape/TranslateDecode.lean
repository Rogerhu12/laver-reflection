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
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by
    simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 9) fun j => digit (slot 6) (slot 8) j (tag k xs)

private theorem read_value (e : Fin 11 → M) (st : Meets e (valueRule references (slot 10))) :
    Step (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) (V e (slot 10)) := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, references, someLt, digit, m_ex, m_and,
    m_or, m_eq, m_lt] at st
  obtain ⟨h,t,z,f,er,_,ht⟩ := st
  refine Or.inl ⟨h,t,z,f,er,?_⟩
  rcases ht with ⟨i,j,et,eh,_⟩|⟨et,_⟩|⟨u,g,et,hg,_⟩|⟨u,v,g,l,hg,hl,hk⟩
  · exact Or.inl ⟨i,j,et,eh⟩
  · exact Or.inr (Or.inl et)
  · exact Or.inr (Or.inr (Or.inl ⟨u,g,et,hg⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨u,v,g,l,hg,hl,?_⟩))
    rcases hk with ⟨et,_⟩|⟨et,_⟩|⟨et,_⟩
    · exact Or.inl et
    · exact Or.inr (Or.inl et)
    · exact Or.inr (Or.inr et)

private theorem read_matrix (e : Fin 11 → M) (st : Meets e (matrixRule references (slot 10))) :
    Step (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) (V e (slot 10)) := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, references, someLt, digit, m_ex, m_and,
    m_or, m_eq, m_lt] at st
  obtain ⟨h,p,f,er,hp⟩ := st
  refine Or.inr (Or.inl ⟨h,p,f,er,?_⟩)
  rcases hp with ⟨ep,ef⟩|⟨u,v,g,l,hk⟩
  · exact Or.inl ⟨ep,ef⟩
  refine Or.inr ⟨u,v,g,l,?_⟩
  rcases hk with ⟨hg,hl,hk⟩|⟨hg,hl,hk⟩|⟨hg,hl,hk⟩
  · refine Or.inl ⟨hg,hl,?_⟩
    rcases hk with ⟨ep,_⟩|⟨ep,_⟩
    · exact Or.inl ep
    · exact Or.inr ep
  · refine Or.inr (Or.inl ⟨hg,hl,?_⟩)
    rcases hk with ⟨ep,ef⟩|⟨ep,ef⟩
    · exact Or.inl ⟨ep,ef⟩
    · exact Or.inr ⟨ep,ef⟩
  · refine Or.inr (Or.inr ⟨hg,hl,?_⟩)
    rcases hk with ⟨ep,_⟩|⟨ep,_⟩
    · exact Or.inl ep
    · exact Or.inr ep

private theorem read_rule (e : Fin 11 → M) (st : Meets e (translationRule references (slot 10))) :
    Step (Seen (V e (slot 6)) (V e (slot 8)) (V e (slot 9))) (V e (slot 10)) := by
  rw [translationRule, m_or, m_or] at st
  rcases st with hv | hm | hb
  · exact read_value _ hv
  · exact read_matrix _ hm
  simp only [row₃, three, LaverReflection.two, references, someLt, digit, m_ex, m_and, m_or,
    m_eq, m_lt] at hb
  obtain ⟨h,b,f,er,k,p,eb,hk⟩ := hb
  refine Or.inr (Or.inr ⟨h,b,f,er,k,p,eb,?_⟩)
  rcases hk with hz | ⟨j,g,ej,hg,ef⟩
  · exact Or.inl hz
  · let σ := ext g (ext j (ext p (ext k (ext f (ext b (ext h e))))))
    exact Or.inr ⟨j,g,ej,hg,V σ (natZ (slot 11) (inc (slot 11))),ef⟩

/-- Preserve the actual row formula and all of its temporary fields.
The common environment contains the original code of the translation tape. -/
def Actual (B c l : M) :=
  ∃ σ : Fin 6 → M, ∀ i, lt i l → ∃ r, Digit B c i r ∧
    Meets (ext r (ext i (ext c (ext l (ext B σ))))) (translationRule references (slot 10))

theorem read_actual (e : Fin 5 → M) (h : sat e I.Direct.independent.translate) :
    ∃ B c l, Actual B c l ∧ Checked B c l ∧ Seen B c l 2 [num 0, e 1, e 0] := by
  change Meets e (LaverReflection.translate (slot 3) (slot 4)) at h
  simp only [LaverReflection.translate, trace, tape, three, LaverReflection.two, someLt, m_ex, m_and, m_lt, m_all] at h
  obtain ⟨d,B,l,c,_,_,_,⟨i,hi,_,last⟩,rows⟩ := h
  refine ⟨B,c,l,⟨ext d e,?_⟩,?_,i,hi,?_⟩
  · intro j hj
    obtain ⟨r,_,read,st⟩ := rows j hj
    refine ⟨r,?_,st⟩
    simp only [digit, someLt, m_ex, m_and, m_lt, m_eq] at read
    exact read
  · intro j hj
    obtain ⟨r,_,read,st⟩ := rows j hj
    refine ⟨r,?_,read_rule _ st⟩
    simp only [digit, someLt, m_ex, m_and, m_lt, m_eq] at read
    exact read
  · simp only [digit, someLt, m_ex, m_and, m_lt, m_eq] at last
    exact last

theorem read (e : Fin 5 → M) (h : sat e I.Direct.independent.translate) :
    ∃ B c l, Checked B c l ∧ Seen B c l 2 [num 0, e 1, e 0] := by
  obtain ⟨B,c,l,_,check,root⟩ := read_actual e h
  exact ⟨B,c,l,check,root⟩

end LTF.B.FromTape.Translate
