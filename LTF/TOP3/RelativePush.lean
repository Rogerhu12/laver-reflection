import LTF.TOP3.RelativeCode

/-! The graph describing a shifted name has a unique output whenever
it is used. Elsewhere the total extension fixes the input. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M} {T : Table s t}
  {P : Slots T h M} {A B : M → M → Prop}
  {U b u v a c d i j k q r x y z : M}

noncomputable def push (T : Table s t) (h b q a : M) : M := by
  classical
  exact if t : ∃ y, Plan T h b q a y then Classical.choose t else a

theorem push_iff : push T h b q a = y ↔
    Plan T h b q a y ∨ (¬ ∃ z, Plan T h b q a z) ∧ a = y := by
  classical
  unfold push
  split
  · rename_i w
    have e := Classical.choose_spec w
    exact ⟨fun l => .inl (l ▸ e),fun l =>
      e.unique (l.resolve_right (fun f => f.1 w))⟩
  · rename_i w
    exact ⟨fun l => .inr ⟨w,l⟩,fun l => (l.resolve_left (fun t => w ⟨_,t⟩)).2⟩

theorem pushDef (T : Table s t) (h b : M) :
    Definable₄ (fun j x y (_ : M) => push T h b j x = y) := by
  unfold Definable₄
  simp only [push_iff]
  apply dp_or
  · exact app₄ (R := fun q a y (_ : M) => Plan T h b q a y) (planDef T h b)
      (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 3)
  apply dp_and
  · apply dp_not
    apply dp_ex
    exact app₄ (R := fun q a y (_ : M) => Plan T h b q a y) (planDef T h b)
      (dt_var 1) (dt_var 2) (dt_var 0) (dt_var 0)
  exact dp_eq (dt_var 1) (dt_var 2)

theorem Family.transported (p : Env.Finite P b) (f : Family P U A)
    (g : Code s b U a A) (w : Row T h q) :
    Code s b (T.action q U) (push T h b q a) (shifted T h A q) := by
  obtain ⟨y,e⟩ := (f.shift w).code p
  have plan : Plan T h b q a y := by
    obtain ⟨c,rfl,_,rfl⟩ := g
    exact ⟨_,_,_,rfl,⟨w.small,rfl⟩,e⟩
  rw [push_iff.mpr (.inl plan)]
  exact e

theorem Family.observed (p : Env.Finite P b) (f : Family P U A)
    (g : Code s b U a A) (w : Row T h q) (_m : lt (T.action q U) s) :
    mem p (push T h b q a) x ↔ A q x := by
  rw [(f.transported p g w).atZero p]
  have zero : Row T h (num 0) := ⟨two_pow_pos _,fun i hi => T.atZero (by
    rw [← w.fix i hi]
    exact T.action_bound _ _)⟩
  obtain ⟨j,z⟩ := compose T (num 0) q
  rw [shiftedAt f zero w z]
  have matchRows (i : M) (_ : le i U) : T.action j i = T.action q i := by
    rw [z.action,T.atZero (T.action_bound _ _)]
  exact ⟨f.congr (z.row zero w) w matchRows,
    f.congr w (z.row zero w) (fun i hi => (matchRows i hi).symm)⟩

#print axioms Family.observed
end LTF.TOP3.Command.Relative
