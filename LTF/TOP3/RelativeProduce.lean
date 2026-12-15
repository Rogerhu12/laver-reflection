import LTF.TOP3.RelativeWrite

/-! All the observation indices in a single model are supplied by
the same bounded table. No bound on the grades of the domain is
used to construct these comparisons. -/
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

noncomputable def comparison (L : Series T h H l) (P : Slots T h M)
    (b v i : M) : Relation P (spanSize i) := by
  classical
  exact if w : le (spanSize i) H then fromBits L P w (cell b v i)
    else ⟨fun _ _ => False,fun _ _ _ _ e => e,fun _ _ _ _ _ e => e⟩

theorem comparisonReads (d : Lines L A b v (S m))
    (hi : lt (spanSize m) H) (h : le i m) :
    Reads L (comparison L P b v i) (cell b v i) := by
  have k := le_trans (spanLe h) (le_of_lt hi)
  rw [comparison,dif_pos k]
  exact fromClosed (d i (lt_succ.mpr h)).1 k

theorem lawful (R : Rows P raw) (d : Lines L A b v (S m))
    (hi : lt (spanSize m) H) (h : le i m)
    (seen : Seen L (spanSize i) C)
    (o : P.ok (C (num 0)) x) (t : P.ok (C (num 0)) y) :
    (comparison L P b v i).holds (x,y) C ↔ A.initial.holds (x,y) C ∧
      ∀ k, lt k i → (same (through R (comparison L P b v k))).holds (x,y) C := by
  obtain ⟨j,r,l,w,rfl,u⟩ := seen
  have a : Active L P (spanSize i) j r x := ⟨l,w,u,o⟩
  have z : Active L P (spanSize i) j r y := ⟨l,w,u,t⟩
  have y' := Assembly.activePair a z
  have read := (comparisonReads d hi h a z).symm.trans
    ((d i (lt_succ.mpr h)).2 _ ⟨_,_,_,rfl,y'⟩)
  have le' := le_trans (spanLe h) (le_of_lt hi)
  have start := spanStart i
  have zero := (A.read L).deny (le_trans start le') (a.cut le' start) (z.cut le' start)
  refine read.trans (and_congr zero ?_)
  apply forall_congr'
  intro k
  apply imp_congr_ctx Iff.rfl
  intro small
  have q := spanStep small
  have prev := comparisonReads d hi (le_trans (le_of_lt small) h)
  exact stageReads R prev (le_trans q le') (a.cut le' q) (z.cut le' q)

theorem produce (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (A : Look P raw) (hi : lt (spanSize m) H) :
    ∃ J : Scale c.series R A m, J.Readable := by
  obtain ⟨v,d⟩ := writeLines c p R A hi
  let bound := radius l s (pair b b)
  let J : Scale c.series R A m :=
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
end Stages
end LTF.TOP3.Command.Relative
