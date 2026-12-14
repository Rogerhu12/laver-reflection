import LTF.TOP3.OrbitCodes
import LTF.TOP3.OrbitPoints
import LTF.A.HoldsCollection

/-! The edge between distant columns is obtained by induction over
the actual column codes. Adjacent edges are the only input. -/
namespace LTF.TOP3.Command
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.D.Internal.Supply (edge)

variable {M : Type} [Ops M] [IsPA M] {s t h H X l i k : M} {T : Table s t}

def segment (H s t u v : M) :=
  sat (ext v (ext u (ext t (ext s (ext H Fin.elim0)))))
    (edge (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))

private theorem segmentDef (H s t u : M) : Definable (segment H s t u) := by
  unfold Definable segment
  apply Cutoff.dp_sat
  intro i
  match i with
  | 0 => exact dt_var 0
  | 1 => exact dt_const u
  | 2 => exact dt_const t
  | 3 => exact dt_const s
  | 4 => exact dt_const H

noncomputable def block (s H X : M) (i : M) := read (pow s (S H)) X i

noncomputable def track (s H X : M) (i : M) := read s (block s H X i)

structure Chain (T : Table s t) (h H l X : M) : Prop where
  high : lt (num 0) H
  existsAt : ∀ i, le i l → ∃ u, Digit (pow s (S H)) X i u ∧
    ColumnM H s u ∧ le h (read s u (num 0))
  next : ∀ i, lt i l → Edge T h H (track s H X i) (track s H X (S i))

namespace Chain
variable (c : Chain T h H l X)
include c

theorem atIndex (b : le i l) :
    Digit (pow s (S H)) X i (block s H X i) ∧
    Saved s H (block s H X i) (track s H X i) ∧ Front s h H (track s H X i) := by
  obtain ⟨u,d,a,g⟩ := c.existsAt i b
  unfold track block
  rw [read_eq d]
  have fit := saved c.high a
  exact ⟨d,fit,makeFront a fit g⟩

private theorem decode (a : le i l) (b : le k l) :
    segment H s t (block s H X i) (block s H X k) ↔
    Edge T h H (track s H X i) (track s H X k) := by
  obtain ⟨_,fi,gi⟩ := c.atIndex a
  obtain ⟨_,fk,gk⟩ := c.atIndex b
  exact edgeAt (ext (block s H X k) (ext (block s H X i) (ext t (ext s (ext H Fin.elim0)))))
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) T gi gk fi fk

theorem along (a : lt i k) (b : le k l) :
    Edge T h H (track s H X i) (track s H X k) := by
  let u := block s H X i
  let P (j : M) := lt i j → le j l → ∃ v, Digit (pow s (S H)) X j v ∧ segment H s t u v
  have d : Definable P := by
    have dp := segmentDef H s t u
    unfold P le Digit
    definable
  have il := le_of_lt (lt_of_lt_of_le a b)
  have get (j : M) (ih : P j) (ij : lt i j) (jl : le j l) :
      Edge T h H (track s H X i) (track s H X j) := by
    obtain ⟨v,e,f⟩ := ih ij jl
    rw [e.unique (c.atIndex jl).1] at f
    exact (c.decode il jl).mp f
  refine get k ?_ a b
  apply induction_on k d
  · exact fun bad => (not_lt_zero _ bad).elim
  intro j ih ij jl
  have ltj := lt_of_lt_of_le (lt_succ_self _) jl
  refine ⟨_,(c.atIndex jl).1,(c.decode il jl).mpr ?_⟩
  rcases lt_succ.mp ij with prev|rfl
  · exact (get _ ih prev (le_of_lt ltj)).trans (c.next j ltj)
  · exact c.next _ ltj

noncomputable def series (c : Chain T h H l X) : Series T h H l where
  col := track s H X
  front i b := (c.atIndex b).2.2
  edge _ _ a b := c.along a b

end Chain
#print axioms Chain.along
end LTF.TOP3.Command
