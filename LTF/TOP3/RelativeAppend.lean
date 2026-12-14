import LTF.TOP3.RelativeProgram

/-! Append the successor comparison using the actual previous bit
table. The upper bound on the index is internal to the PA model. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

theorem closedLine (R : Rows P raw) (a : Grades P raw g m)
    (z : Lines L P raw g b v i) (hi : le (add i i) H) :
    Closed L (box P) (add i i) (line L P raw g b v i) := by
  rcases zero_or_succ i with rfl|⟨k,rfl⟩
  · rw [firstLine]
    exact (readsGuard a L _ _).rep.closed hi
  rw [twiceStep] at hi ⊢
  have small := le_trans (le_of_lt (lt_succ_self _)) (le_trans
    (le_of_lt (lt_succ_self _)) hi)
  have prev := fromClosed (z k (lt_succ_self _)).1 small
  have step := advance prev R hi
  rw [nextLine]
  exact ((readsGuard a L (S k) _).rep.both step.rep).closed hi

theorem copyLines (u : Lines L P raw g b v n)
    {w : M} (copy : ∀ i, lt i n → cell b w i = cell b v i) :
    Lines L P raw g b w n := by
  intro i h
  rw [copy i h]
  have k := u i h
  refine ⟨k.1,fun z t => ?_⟩
  rw [line_eq (L := L) (P := P) (raw := raw) (g := g) copy (le_of_lt h)]
  exact k.2 z t

variable (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
  (a : Grades P raw g m)
include c p R a

theorem appendLine (hi : le (add n n) H)
    (u : Lines c.series P raw g (radius l s (pair b b)) v n) :
    ∃ w, Lines c.series P raw g (radius l s (pair b b)) w (S n) := by
  let d := radius l s (pair b b)
  obtain ⟨w,copy,write⟩ := insert d v n (lineDef c p R a d v n)
  have sync (z) (k : Admits c.series (box P) (add n n) z) :
      cell d w n z ↔ line c.series P raw g d v n z :=
    write z (k.low (finite p))
  refine ⟨w,?_⟩
  intro i h
  rcases lt_succ.mp h with h|rfl
  · exact copyLines u copy i h
  refine ⟨Closed.sync (fun z k => (sync z k).symm) (closedLine R a u hi),?_⟩
  intro z k
  rw [line_eq (L := c.series) (P := P) (raw := raw) (g := g) copy (le_refl _)]
  exact sync z k

theorem writeLines (hi : lt (add m m) H) :
    ∃ v, Lines c.series P raw g (radius l s (pair b b)) v (S m) := by
  let d := radius l s (pair b b)
  let K (n : M) := le n (S m) → ∃ v, Lines c.series P raw g d v n
  have dk : Definable K := by
    unfold Definable K
    apply dp_imp
    · unfold le
      exact dp_or (dp_lt (dt_var 0) (dt_const (S m))) (dp_eq (dt_var 0) (dt_const (S m)))
    apply dp_ex
    exact app₂ (R := Lines c.series P raw g d) (linesDef c p R a d) (dt_var 0) (dt_var 1)
  suffices t : K (S m) from t (le_refl _)
  apply induction_on (S m) dk
  · exact fun _ => ⟨num 0,fun i k => (not_lt_zero _ k).elim⟩
  intro n ih h
  have k := lt_of_lt_of_le (lt_succ_self _) h
  obtain ⟨v,u⟩ := ih (le_of_lt k)
  exact appendLine c p R a (le_trans (twiceLe (lt_succ.mp k)) (le_of_lt hi)) u

#print axioms writeLines
end Assembly
end LTF.TOP3.Command.Relative
