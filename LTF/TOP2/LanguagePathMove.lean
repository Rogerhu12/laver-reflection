import LTF.TOP2.LanguagePathLow

/-!
# Moving a branch with a path

Use a possibility at the last point of the interval. The row can
be used on the whole interval except that last step. The path
is already present at the moved start by downward reflection for
lengths below the base. The original tape and indices are unchanged.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Short
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

theorem translated {A : Slots T h M} {L : Series T h H l} {a b : Point L A}
    (step : Point.Step n a b) (row : Row T h j) (endAt : lt (T.action j (b.col H)) s) :
    ∃ a' b', Point.Move a a' ∧ Point.Step n a' b' ∧
      a'.col = image T j a.col ∧ a'.arg = A.push j a.arg := by
  have sm : lt (T.action j (a.col H)) s := by
    rcases zero_le n with pos|e
    · have f := Point.forward step pos
      exact lt_of_le_of_lt (T.act_mono (le_of_lt (f.before (le_refl _) (le_refl _)))) endAt
    rw [← e] at step
    rw [Point.same step]
    exact endAt
  obtain ⟨a',mov,tm,col,arg⟩ := Point.translate a row sm
  obtain ⟨b',_,tm',col',arg'⟩ := Point.translate b row endAt
  obtain ⟨time,keep,q,r,src,dst⟩ := step
  obtain ⟨z,c⟩ := compose T j q
  refine ⟨a',b',mov,⟨?_,?_,z,c.row row r,?_,?_⟩,col,arg⟩
  · rw [tm',tm,time]
  · rw [arg',arg,keep]
  · rw [tm,col,src,c.image_eq]
  · rw [tm',col',dst,c.image_eq]

theorem reveal {k : Nat}
    (step : Point.Step (num (k+1)) w o) (low : lt n h)
    (atX : Env.At d b w.arg i x)
    (possible : ¬ (look g p).absent (o.col (num 0)) x n) :
    ∃ w' o' : Assign c g p d, Point.Move w w' ∧ Point.Step (num k) w' o' ∧
      ∃ x', Env.At d b w'.arg i x' ∧ Look.path raw (w'.col (num 0)) x' n := by
  have hit : ∃ j, Row T h j ∧ lt (T.action j (o.col (num 0))) s ∧
      Look.path raw (T.action j (o.col (num 0))) (P.push j x) n :=
    Classical.byContradiction (fun no => possible (fun j r sm e => no ⟨j,r,sm,e⟩))
  obtain ⟨j,row,sm,path⟩ := hit
  obtain ⟨u,first,last⟩ := Frame.numeral (k := k)
    (F := Point.frame c.series (Env.slots (finite g p) d)) step
  have limit := lt_of_le_of_lt (T.act_mono
    (le_of_lt (Point.forward last zero_lt_one).sep)) sm
  obtain ⟨w',o',mov,travel,col,arg⟩ := translated first row limit
  have start := w'.front.bound (zero_le _)
  rw [col] at start
  have label : Env.At d b w'.arg i (P.push j x) := by
    rw [arg]
    exact Env.moved (finite g p) w.valid row start atX
  refine ⟨w',o',mov,travel,_,label,?_⟩
  have later : le (w'.col (num 0)) (T.action j (o.col (num 0))) := by
    rw [col]
    have pos : lt (num 0 : M) (num (k+1)) := num_lt.mpr (Nat.zero_lt_succ k)
    exact T.act_mono (le_of_lt ((Point.forward step pos).before (zero_le _) (zero_le _)))
  exact (look g p).down (Env.Good.ok w'.valid label) later sm
    (Names.oldFits (lt_of_lt_of_le low w'.front.start)) path

theorem advance (step : Point.Step n w o) (atX : Env.At d b w.arg i x)
    (pos : lt (num 0) n)
    (path : Look.path raw (w.col (num 0)) x a) :
    Look.path raw (o.col (num 0)) x a :=
  (look g p).up (Env.Good.ok w.valid atX)
    (le_of_lt ((Point.forward step pos).before (zero_le _) (zero_le _)))
    (o.front.bound (zero_le _)) path

#print axioms reveal
#print axioms advance
end LTF.TOP3.Command.Heredity.Expiry.Short
