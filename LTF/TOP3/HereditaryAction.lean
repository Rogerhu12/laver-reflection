import LTF.TOP3.HereditaryRows

/-! At a successor stage old labels are kept unchanged. A new name
has its code offset by the old bound. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

def joint (p : Env.Finite P b) (j x y : M) :=
  (lt x b ∧ P.push j x = y) ∨
    ∃ a c, x = add b a ∧ (Relative.slots p).push j a = c ∧ y = add b c

theorem jointOld (p : Env.Finite P b) (r : lt x b) :
    joint p j x y ↔ P.push j x = y := by
  constructor
  · rintro (h|⟨a,_,e,_⟩)
    · exact h.2
    rw [e] at r
    exact (not_lt_of_le (le_add_right ..) r).elim
  exact fun h => .inl ⟨r,h⟩

theorem jointNew (p : Env.Finite P b) :
    joint p j (add b x) y ↔ add b ((Relative.slots p).push j x) = y := by
  constructor
  · rintro (h|⟨a,_,e,rfl,rfl⟩)
    · exact (not_lt_of_le (le_add_right ..) h.1).elim
    rw [add_left_cancel e]
  intro h
  exact .inr ⟨_,_,rfl,rfl,h.symm⟩

private theorem splitLabel (x b : M) : lt x b ∨ ∃ a, x = add b a := by
  rcases lt_trichotomy x b with l|rfl|l
  · exact .inl l
  · exact .inr ⟨_,(add_zero _).symm⟩
  obtain ⟨z,k⟩ := lt_iff_add.mp l
  exact .inr ⟨S z,k⟩

private theorem total (p : Env.Finite P b) (j x : M) : ∃ y, joint p j x y := by
  rcases splitLabel x b with l|⟨a,rfl⟩
  · exact ⟨_,(jointOld p l).mpr rfl⟩
  exact ⟨_,(jointNew p).mpr rfl⟩

noncomputable def push (p : Env.Finite P b) (j x : M) := Classical.choose (total p j x)

theorem pushOld (p : Env.Finite P b) (l : lt x b) : push p j x = P.push j x :=
  ((jointOld p l).mp (Classical.choose_spec (total p j x))).symm

theorem pushNew (p : Env.Finite P b) (j x : M) :
    push p j (add b x) = add b ((Relative.slots p).push j x) :=
  ((jointNew p).mp (Classical.choose_spec (total p j (add b x)))).symm

theorem pushGraph (p : Env.Finite P b) : push p j x = y ↔ joint p j x y := by
  rcases splitLabel x b with l|⟨a,rfl⟩
  · rw [jointOld p l,pushOld p l]
  rw [jointNew,pushNew]

theorem pushDef (p : Env.Finite P b) :
    Definable₄ (fun j x y (_ : M) => push p j x = y) := by
  unfold Definable₄
  simp only [pushGraph]
  unfold joint
  repeat' first
    | apply (Relative.finite p).dpPush
    | apply p.dpPush
    | apply dp_or
    | apply dp_and
    | apply dp_ex
    | apply dp_eq
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

#print axioms pushDef
end LTF.TOP3.Command.Heredity
