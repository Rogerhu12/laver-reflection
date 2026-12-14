import LTF.TOP3.Reading

/-! T3-R. Read the raw equation on the very name produced by the
representation formula, and identify its quotient members. -/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn atRel)
variable {M : Type} [Ops M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} (R : Reading a ρ r)

def Boundary (W : α) : Prop := ∃ w, R.link w W ∧ sat (ext w ρ) a.raw

def Copied (x : α) : Prop :=
  ∃ b d, R.link b x ∧ sat (ext d (ext b ρ)) a.copy

theorem represented (rep : sat ρ a.represented) : ∃ W, R.Boundary W := by
  rw [I.Levels.represented,sat_ex] at rep
  obtain ⟨w,rep⟩ := rep
  rw [sat_and,sat_and] at rep
  have typed : sat (ext w ρ) (Rows.un 1 a.upper 0) := rep.1
  rw [atUn 1] at typed
  obtain ⟨W,hW⟩ := (R.typed w).mp typed
  exact ⟨W,w,hW,rep.2.1⟩

private theorem rawAt (w b : M) (h : sat (ext w ρ) a.raw) :
    sat (ext b (ext w ρ)) a.edge ↔
      (∃ d, sat (ext d (ext b ρ)) a.copy) ∧ sat (ext b ρ) a.upper := by
  rw [I.Levels.raw,sat] at h
  have e : sat (ext b (ext w ρ)) (.iff (Rows.rel 2 a.edge 0 1)
      (.and (.ex (Rows.rel 3 a.copy 0 1)) (Rows.un 2 a.upper 0))) := h b
  simp only [sat_iff,sat_and,sat_ex,atRel 2,atRel 3,atUn 2] at e
  exact e

theorem boundaryAt {W : α} (h : R.Boundary W) (x : α) :
    r x W ↔ R.Copied x := by
  obtain ⟨w,hw,raw⟩ := h
  obtain ⟨d,hd⟩ := R.onto x
  rw [← R.mem hd hw]
  constructor
  · rintro ⟨b,edge,hb⟩
    obtain ⟨u,hu⟩ := ((rawAt w b raw).mp edge).1
    exact ⟨b,u,hb,hu⟩
  · rintro ⟨b,u,hb,hu⟩
    exact ⟨b,(rawAt w b raw).mpr ⟨⟨u,hu⟩,(R.typed b).mpr ⟨x,hb⟩⟩,hb⟩

/-- The object specified by a separate rank construction can use the
representation name if its extension agrees and the quotient is extensional. -/
theorem boundaryOfCopied {W : α} (rep : sat ρ a.represented)
    (sep : ∀ x y, (∀ z, r z x ↔ r z y) → x = y)
    (row : ∀ x, r x W ↔ R.Copied x) : R.Boundary W := by
  obtain ⟨U,hU⟩ := R.represented rep
  have eq : U = W := sep U W (fun x => (R.boundaryAt hU x).trans (row x).symm)
  exact eq ▸ hU

#print axioms represented
#print axioms boundaryAt
#print axioms boundaryOfCopied
end LTF.TOP3.Reading
