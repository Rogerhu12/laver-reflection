import LTF.TOP3.FullReject

/-! Read the positive component of the table at a given column.
On an actual edge, the old assignment travels with that edge. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


noncomputable abbrev matrixAt (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (v : M) (hi : lt d H) (low : lt a d) :=
  hull c.series (Env.slots (finite g p) d) (le_of_lt (affordable hi low)) (Pos v a)

theorem matrixAt_iff (high : lt d H) (low : lt a d) (w : Assign c g p d) :
    (matrixAt c g p v high low).holds w.arg w.col ↔
      (verdict c g p v high a).pos w := by
  unfold verdict CheckAt
  rw [testPos _ _ _ high low]
  exact Iff.rfl

noncomputable def previous (w u : Assign c g p d) (row : Row T h j)
    (edge : Edge T h H (image T j w.col) u.col) : Assign c g p d :=
  ⟨u.col,u.time,(Env.slots (finite g p) d).push j w.arg,u.bound,u.src,u.front,
    (Env.slots (finite g p) d).extend
      ((Env.slots (finite g p) d).valid w.valid row (edge.src.bound (zero_le _)))
      (le_of_lt (edge.before (zero_le _) (zero_le _))) (u.front.bound (zero_le _))⟩

theorem raiseVerdict (high : lt d H) (low : lt a d)
    (row : Row T h j) (edge : Edge T h H (image T j w.col) u.col)
    (yes : (verdict c g p v high a).pos w) :
    (verdict c g p v high a).pos (previous w u row edge) := by
  have l := le_of_lt (affordable high low)
  let B := matrixAt c g p v high low
  apply (matrixAt_iff high low _).mp
  have sm := edge.src.bound (zero_le _)
  exact B.along l edge ((Env.slots (finite g p) d).valid w.valid row sm)
    (B.move (w.front.cut l) w.valid row (edge.src.bound l)
      ((matrixAt_iff high low _).mpr yes))

theorem copySteps (step : Point.Step n u o) (time : w.time = u.time)
    (col : w.col = u.col) : ∃ w', Point.Step n w w' := by
  rcases zero_le n with pos|z
  · have edge := Point.forward step pos
    have valid := w.valid
    rw [col] at valid
    have t := (Env.slots (finite g p) d).extend valid
      (le_of_lt (edge.before (zero_le _) (zero_le _))) (o.front.bound (zero_le _))
    let w' : Assign c g p d := ⟨o.col,o.time,w.arg,o.bound,o.src,o.front,t⟩
    obtain ⟨h,_,j,row,src,dst⟩ := step
    refine ⟨w',?_,rfl,j,row,?_,dst⟩
    · rw [time]; exact h
    rw [time,col]; exact src
  rw [← z]
  exact ⟨w,(Point.frame c.series (Env.slots (finite g p) d)).refl w⟩

theorem inputNe (a : M) : input a ≠ num 1 := by
  have l : lt (num 1) (input a) :=
    lt_of_lt_of_le (num_lt.mpr (show 1 < 2 by decide)) (le_add_left ..)
  intro eq
  rw [eq] at l
  exact lt_irrefl _ l

theorem outputNe (a : M) : output a ≠ num 1 := by
  have l : lt (num 1) (output a) :=
    lt_of_lt_of_le (num_lt.mpr (show 1 < 2 by decide))
      (le_trans (show le (num 2) (input a) from le_add_left ..) (le_add_right ..))
  intro eq
  rw [eq] at l
  exact lt_irrefl _ l

#print axioms raiseVerdict
#print axioms copySteps
end LTF.TOP3.Command.Heredity.Expiry