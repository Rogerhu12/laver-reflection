import LTF.TOP3.FullDouble
import LTF.TOP3.NameInfLaw

/-! The old numeral and limit names can be used as constants.
A variable may also denote an arbitrary equivalent representative. -/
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


open Names (beta omega)
open LTF.H6.Names (mem)

def atOld (w : Assign c g p d) (i x : M) :=
  Env.At d b w.arg i x ∧ Names.Ok s (w.col (num 0)) x

theorem atOld.edit (e : atOld w i x) (alt : Alt j w u) (ne : i ≠ j) : atOld u i x :=
  ⟨(alt.2.2 _ ne _).mp e.1,by rw [← alt.2.1]; exact e.2⟩

theorem atOld.later (e : atOld w i x) (step : Point.Step n w u) : atOld u i x := by
  have low : le (w.col (num 0)) (u.col (num 0)) := by
    rcases zero_le n with h|h
    · exact le_of_lt ((Point.forward step h).before (zero_le _) (zero_le _))
    rw [← h] at step
    rw [Point.same step]
    exact le_refl _
  exact ⟨by rw [step.2.1]; exact e.1,u.front.bound (zero_le _),e.2.2.mono low low⟩

def atFixed (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i x : M)
    (fix : ∀ j, lt h s → Row T h j → Names.push s t j x = x) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds w := atOld w i x
  stable := fun step a => a.later step
  cov := by
    rintro w u ⟨j,row,col,arg⟩ a
    have sm : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← col]
      exact u.front.bound (zero_le _)
    have low := T.act_ge (le_of_lt a.2.1) j
    have h : P.push j x = x :=
      (g.base.step a.2 row sm).trans (fix _ (lt_of_le_of_lt w.front.start a.2.1) row)
    constructor
    · rw [arg]
      have t := Env.moved (finite g p) w.valid row sm a.1
      change Env.At _ _ _ _ (P.push j x) at t
      rwa [h] at t
    rw [col]
    exact ⟨sm,a.2.2.mono low low⟩

theorem installOld (w : Assign c g p d) (l : lt i d) (o : Names.Ok s (w.col (num 0)) x) :
    ∃ u, Alt i w u ∧ atOld u i x := by
  obtain ⟨f,fv,m,t⟩ := Env.install (finite g p) w.valid l (oldPresent g p o)
  exact ⟨⟨w.col,w.time,f,w.bound,w.src,w.front,fv⟩,⟨rfl,rfl,m⟩,t,o⟩

theorem readOld (tbl : Certified c g p v d) (high : lt d H)
    (l : lt (Names.holds i j) d) (a : atOld w i x) (m : atOld w j y)
    (e : mem x y) : (verdict c g p v high (Names.holds i j)).pos w :=
  fullEdge (w := w) tbl high l a.1 m.1 ((g.base.entry m.2 x).mpr ⟨a.2,e⟩)

#print axioms installOld
#print axioms readOld
end LTF.TOP3.Command.Heredity.Expiry