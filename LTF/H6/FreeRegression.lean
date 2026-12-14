import LTF.H6.ToFreePA
import LTF.H6.FreeTower
import LTF.H6.Literal

/-!
# Literal and quantified regressions for partial decisions

All sequents use the same selector for the two constructors and for
the container test. The literal rules inspect the supplied reading's
actual truth slot. No global decidability hypothesis is needed.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Tower (names selector)
open Choice (atomT negativeT val_atom val_negative chart)
open LTF.L1.ZFStep (LiteralCase literal)
variable {n : Nat}

theorem emptyPA (h : Term n) :
    Proof [] (validF selector h (.num B.ZAx.empty.form.code)) :=
  (ofValidPA selector h _).mp (Literal.emptyPA h)

theorem pairPA (h : Term n) :
    Proof [] (validF selector h (.num B.ZAx.pair.form.code)) :=
  (ofValidPA selector h _).mp (Literal.pairPA h)

def containerT (i j : Term n) :=
  atomT 4 i (negativeT (atomT 4 j (negativeT (atomT 1 i j))))

/-- Universally close the free name. The selected negative witness
of the inner universal is the singleton of the assigned object. -/
theorem containersPA (h i j : Term n) :
    Proof [] (.imp (.neg (.eq i j)) (validF selector h (containerT i j))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,sat,sat,sat_valid,containerT,val_atom,val_negative,val_atom,val_negative,val_atom]
  exact fun ne => ofValid (Tower.gen _ (Scope.contained (val ρ h) _ _ ne))

theorem everyContained (h : Term n) :
    Proof [] (validF selector h (containerT (.num 0) (.num 1))) := by
  apply I.consequence
  intro N _ _ ρ _
  have a := soundCtx (containersPA h (.num 0) (.num 1)) ρ (fun _ k => (List.not_mem_nil k).elim)
  have p : (num 0 : N) ≠ num 1 := fun e => Nat.zero_ne_one (num_inj.mp e)
  exact a p

variable {M : Type} [Ops M] [IsPA M]

private theorem readAt (z : B.ZAx) (σ : Fin 7 → M) (hc : σ 0 = num z.form.code)
    (good : Choice.Valid (names (num 0 : M)) (chart selector) (num z.form.code)) :
    sat σ (bottom selector) := by
  rw [bottom,holdsAt]
  change Valid (names (num 0)) (chart selector) (σ 0)
  rw [hc]
  exact ofValid good

variable (r : I.Lines.Reading) (hr : r.truth = bottom selector)

include hr in
theorem emptyCase : LiteralCase r .empty := by
  unfold LiteralCase
  apply I.consequence
  intro A _ _ σ ctx
  have hx : sat σ (literal .empty) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.empty.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub]
  exact readAt .empty _ hc (Literal.validEmpty _)

include hr in
theorem pairCase : LiteralCase r .pair := by
  unfold LiteralCase
  apply I.consequence
  intro A _ _ σ ctx
  have hx : sat σ (literal .pair) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.pair.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub]
  exact readAt .pair _ hc (Literal.validPair _)

#print axioms emptyPA
#print axioms pairPA
#print axioms everyContained
#print axioms emptyCase
#print axioms pairCase
end LTF.H6.Free
