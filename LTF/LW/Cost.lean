import LTF.LW.Anchor
import LTF.LW.Cells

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

/-- At the fixed reading, the fixed anchor and the two cell guards
are already paid for. The remaining scalar bound is both necessary
and sufficient, without any premise from the representation proof. -/
theorem criterion : Proof Endpoint.r.selected (.iff Endpoint.available
    (.neg (.lt (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6))))
      (.add (.var 0) (.num 322))))) := by
  let Γ := Endpoint.r.selected
  let b : Form 8 := .neg (.lt (Laver.Arith.next (Laver.Arith.next
    (.add (.var 7) (.var 6)))) (.add (.var 0) (.num 322)))
  have e := shortfall Endpoint.r
  refine .pair (.intro ?_) (.intro ?_)
  · exact (e.fst.more Endpoint.available).mp
      (L1.Clock.necessary (Proof.here L1.Clock.visit Γ)).snd
  · have late : Proof (b :: Γ) (L1.Clock.fit G.UnitPA.Coded.start) :=
      (e.snd.more b).mp (.here _ _)
    have guarded : Proof (L1.Clock.clock :: raiseCtx (b :: Γ))
        (L1.Clock.bot L1.Clock.cells) := by
      apply cells.weak
      intro p hp
      rcases List.mem_cons.mp hp with eq|old
      · exact List.mem_cons.mpr (.inl eq)
      · exact .tail _ (.tail _ old)
    exact L1.Clock.permitted (baseTime.more b) late guarded

#print axioms shortfall
#print axioms criterion
end LTF.LW
