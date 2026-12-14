import LTF.TOP3.RelativeStageDef

/-! Arithmetic induction appends one comparison at a time, keeping
all earlier bit predicates unchanged. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

namespace Stages
open Assembly (box finite Reads cell fromBits fromClosed Difference Member dpPath)

variable (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
  (A : Look P raw)
include c p R A

theorem appendLine (hi : le (spanSize n) H)
    (u : Lines c.series A (radius l s (pair b b)) v n) :
    ∃ w, Lines c.series A (radius l s (pair b b)) w (S n) := by
  let d := radius l s (pair b b)
  obtain ⟨w,copy,write⟩ := Assembly.insert d v n (lineDef c p R A d v n)
  have sync (z) (k : Admits c.series (box P) (spanSize n) z) :
      cell d w n z ↔ line c.series A d v n z :=
    write z (k.low (finite p))
  refine ⟨w,?_⟩
  intro i h
  rcases lt_succ.mp h with h|rfl
  · exact copyLines u copy i h
  refine ⟨Closed.sync (fun z k => (sync z k).symm) (closedLine R u hi),?_⟩
  intro z k
  rw [copyLine (L := c.series) (A := A) copy (le_refl _)]
  exact sync z k

theorem writeLines (hi : lt (spanSize m) H) :
    ∃ v, Lines c.series A (radius l s (pair b b)) v (S m) := by
  let d := radius l s (pair b b)
  let K (n : M) := le n (S m) → ∃ v, Lines c.series A d v n
  have dk : Definable K := by
    unfold Definable K
    apply dp_imp
    · unfold le
      exact dp_or (dp_lt (dt_var 0) (dt_const (S m))) (dp_eq (dt_var 0) (dt_const (S m)))
    apply dp_ex
    exact app₂ (R := Lines c.series A d) (linesDef c p R A d) (dt_var 0) (dt_var 1)
  suffices t : K (S m) from t (le_refl _)
  apply induction_on (S m) dk
  · exact fun _ => ⟨num 0,fun i k => (not_lt_zero _ k).elim⟩
  intro n ih h
  have k := lt_of_lt_of_le (lt_succ_self _) h
  obtain ⟨v,u⟩ := ih (le_of_lt k)
  exact appendLine c p R A (le_trans (spanLe (lt_succ.mp k)) (le_of_lt hi)) u

#print axioms writeLines
end Stages
end LTF.TOP3.Command.Relative
