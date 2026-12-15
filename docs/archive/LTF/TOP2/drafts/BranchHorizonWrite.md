import LTF.TOP2.BranchHorizonLine

/-!
# Writing every internal index

Both the induction and the resulting dictionary use ordinary PA
predicates. A single mask contains the whole comparison table.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D G : M → M}
  {raw : M → M → M → Prop}

variable {X : M}

namespace Tabulate
open Assembly (box cell dpPath)
open Stages (dpStep dpAdmits)

variable (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (F : Seed c.series P)
include c p R F

theorem lineDef (d v i : M) :
    Definable (line c.series raw F d v i) := by
  unfold Definable line
  repeat' first
    | apply app₂ F.dp
    | apply dpStep c p R d
    | apply dp_lt
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dt_var
    | apply dt_const

theorem linesDef (d : M) :
    Definable₂ (Lines c.series raw F d) := by
  unfold Definable₂ Lines Closed line spanSize S
  repeat' first
    | apply app₂ F.dp
    | apply dpStep c p R d
    | apply dpPath c p
    | apply dpAdmits c p
    | apply dp_mark
    | apply dp_not
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_eq
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem appendLine (hi : le (spanSize n) H)
    (u : Lines c.series raw F (radius l s (pair b b)) v n) :
    ∃ w, Lines c.series raw F (radius l s (pair b b)) w (S n) := by
  let d := radius l s (pair b b)
  obtain ⟨w,copy,write⟩ := Assembly.insert d v n (lineDef c p R F d v n)
  have sync (z) (k : Admits c.series (box P) (spanSize n) z) :
      cell d w n z ↔ line c.series raw F d v n z :=
    write z (k.low (Assembly.finite p))
  refine ⟨w,?_⟩
  intro i h
  rcases lt_succ.mp h with h|rfl
  · exact copyLines u copy i h
  refine ⟨Closed.sync (fun z k => (sync z k).symm) (closedLine R u hi),?_⟩
  intro z k
  rw [copyLine (L := c.series) (raw := raw) (F := F) copy (le_refl _)]
  exact sync z k

theorem writeLines (hi : lt (spanSize m) H) :
    ∃ v, Lines c.series raw F (radius l s (pair b b)) v (S m) := by
  let d := radius l s (pair b b)
  let K (n : M) := le n (S m) → ∃ v, Lines c.series raw F d v n
  have dk : Definable K := by
    unfold Definable K
    apply dp_imp
    · unfold le
      exact dp_or (dp_lt (dt_var 0) (dt_const (S m))) (dp_eq (dt_var 0) (dt_const (S m)))
    apply dp_ex
    exact app₂ (R := Lines c.series raw F d) (linesDef c p R F d) (dt_var 0) (dt_var 1)
  suffices t : K (S m) from t (le_refl _)
  apply induction_on (S m) dk
  · exact fun _ => ⟨num 0,fun i k => (not_lt_zero _ k).elim⟩
  intro n ih h
  have k := lt_of_lt_of_le (lt_succ_self _) h
  obtain ⟨v,u⟩ := ih (le_of_lt k)
  exact appendLine c p R F (le_trans (spanLe (lt_succ.mp k)) (le_of_lt hi)) u

#print axioms linesDef
#print axioms writeLines
end Tabulate
end LTF.TOP3.Command.Relative.Horizon

