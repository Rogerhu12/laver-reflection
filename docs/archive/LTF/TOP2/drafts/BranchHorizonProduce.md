import LTF.TOP2.BranchHorizonWrite

/-!
# Reading the cumulative comparisons back

All admissible labels use the same arithmetic cell predicate,
including labels outside the original grade-zero domain.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {F : Seed L P} {X : M}

namespace Tabulate
open Assembly (box Reads cell fromClosed)
open Stages (comparison stageReads)

theorem comparisonReads (d : Lines L raw F b v (S m))
    (hi : lt (spanSize m) H) (h : le i m) :
    Reads L (comparison L P b v i) (cell b v i) := by
  have k := le_trans (spanLe h) (le_of_lt hi)
  rw [comparison,dif_pos k]
  exact fromClosed (d i (lt_succ.mpr h)).1 k

theorem lawful (R : Rows P raw) (d : Lines L raw F b v (S m))
    (hi : lt (spanSize m) H) (h : le i m)
    (seen : Seen L (spanSize i) C)
    (o : P.ok (C (num 0)) x) (t : P.ok (C (num 0)) y) :
    (comparison L P b v i).holds (x,y) C ↔ (F.test i).holds (x,y) C ∧
      ∀ k, lt k i → (same (through R (comparison L P b v k))).holds (x,y) C := by
  obtain ⟨j,r,l,w,rfl,u⟩ := seen
  have a : Active L P (spanSize i) j r x := ⟨l,w,u,o⟩
  have z : Active L P (spanSize i) j r y := ⟨l,w,u,t⟩
  have y' := Assembly.activePair a z
  have read := (comparisonReads d hi h a z).symm.trans
    ((d i (lt_succ.mpr h)).2 _ ⟨_,_,_,rfl,y'⟩)
  have le' := le_trans (spanLe h) (le_of_lt hi)
  have zero := F.read i le' a z
  refine read.trans (and_congr zero ?_)
  apply forall_congr'
  intro k
  apply imp_congr_ctx Iff.rfl
  intro small
  have q := spanStep small
  have prev := comparisonReads d hi (le_trans (le_of_lt small) h)
  exact stageReads R prev (le_trans q le') (a.cut le' q) (z.cut le' q)

theorem produce (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (F : Seed c.series P) (hi : lt (spanSize m) H) :
    ∃ J : Ladder c.series R F m, J.Readable := by
  obtain ⟨v,d⟩ := writeLines c p R F hi
  let bound := radius l s (pair b b)
  let J : Ladder c.series R F m :=
    ⟨hi,comparison c.series P bound v,fun {_ _ _ _} h s x y => lawful R d hi h s x y⟩
  refine ⟨J,cell bound v,?_,?_⟩
  · unfold Definable₂ cell
    repeat' first
      | apply dp_and
      | apply dp_lt
      | apply dp_mark
      | apply dt_const
      | apply dt_var
  intro i a j x y h l r
  exact comparisonReads d hi h l r

#print axioms produce
end Tabulate
end LTF.TOP3.Command.Relative.Horizon

