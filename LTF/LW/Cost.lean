import LTF.LW.Anchor

/-! A check of what can be inferred using only the timing equations.
This file does not select a different schedule or replace a trial. -/
namespace LTF.LW
open Laver.Arith LTF.A.Model

/-- Reassociate the variable-dependent bound without evaluating the
variable. This is valid in models with nonstandard indices. -/
theorem cost {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) :
    val ρ (I.Query.lastIndex G.UnitPA.Coded.start (.num 8)) = add (ρ 0) (num 322) := by
  let t : Term 0 := I.Query.lastIndex (.add (.num 2) (.num 162)) (.num 8)
  have e : val (M := M) Fin.elim0 t = num 322 := sound (A.Outer.norm t) Fin.elim0
  rw [← e]
  simp only [t,I.Query.lastIndex,G.UnitPA.Coded.start,G.UnitPA.Coded.index,val,
    I.Query.distance,add_assoc]

/-- The exact gap expressed in the original block and assignment
slots. Only the grouped length identity is used for this equivalence. -/
theorem shortfall (r : I.Lines.Reading) :
    Proof r.selected (.iff (L1.Clock.fit G.UnitPA.Coded.start)
      (.neg (.lt (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6))))
        (.add (.var 0) (.num 322))))) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have l := soundCtx (L1.Clock.selectedLength r) ρ ctx
  rw [sat] at l
  rw [sat_iff,L1.Clock.fit,sat,sat,l,cost]
  rfl

#print axioms shortfall
end LTF.LW
