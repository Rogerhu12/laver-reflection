import LTF.TOP2.LanguagePathMove

/-!
# Two failed numeral comparisons give a genuine two-edge path

Preserve the negative signs through the first move. At the second
test the label is known to have a child. The two witnesses for
membership are installed into the original assignment.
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
open LTF.TOP3.Command.Heredity.Unique (Alt)

def pathC (i j k : M) :=
  existsC j (existsC k (conj (holds j i) (holds k j)))

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem pathYes (lo : lt (pathC i j k) d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (atX : Env.At d b w.arg i x)
    (path : Look.path raw (w.col (num 0)) x (S (S (num 0))))
    (step : Point.Step (num 6) w o) :
    (verdict c g p v hi (pathC i j k)).pos o := by
  obtain ⟨y,m,next⟩ := Look.pathStep.mp path
  obtain ⟨z,e,_⟩ := Look.pathStep.mp next
  have oy := (restrictedRows g p).member (Env.Good.ok w.valid atX) m
  have oz := (restrictedRows g p).member oy e
  have sub := (exLow lo).2
  obtain ⟨f,fv,off,atY⟩ := Env.install (finite g p) w.valid (exLow lo).1 oy
  obtain ⟨r,rv,same,atZ⟩ := Env.install (finite g p) fv (exLow sub).1 oz
  let u : Assign c g p d := ⟨w.col,w.time,f,w.bound,w.src,w.front,fv⟩
  let u' : Assign c g p d := ⟨w.col,w.time,r,w.bound,w.src,w.front,rv⟩
  have left : Alt j w u := ⟨rfl,rfl,off⟩
  have right : Alt k u u' := ⟨rfl,rfl,same⟩
  have h := (exLow sub).2
  have a := fullEdge (w := u') tbl hi (conjLow h).1 ((same _ jk _).mp atY)
    ((same _ ik _).mp ((off _ ij _).mp atX)) m
  have b := fullEdge (w := u') tbl hi (conjLow h).2 atZ ((same _ jk _).mp atY) e
  apply logic.exLater (k := 4) lo step left
  intro z' t
  apply logic.exLater (k := 2) sub t right
  intro w' q
  exact logic.andYes h q a b

theorem collision (pos : lt (S (S (num 0))) h)
    (lo : lt (pathC i j k) d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (left : lt (equal i a) d) (right : lt (equal i r) d)
    (xi : lt i d) (zero : atOld w a (beta (num 0))) (one : atOld w r (beta (S (num 0))))
    (step : Point.Step (num 8) w o)
    (neq0 : (verdict c g p v hi (equal i a)).neg w)
    (neq1 : (verdict c g p v hi (equal i r)).neg w)
    (no : (verdict c g p v hi (pathC i j k)).neg w) : False := by
  have p₁ := lt_trans (lt_succ_self _) pos
  have p₀ := lt_trans (lt_succ_self _) p₁
  obtain ⟨x,atX⟩ := Env.Good.get w.valid xi
  have last : Env.At d b o.arg i x := by rw [step.2.1]; exact atX
  have may : ¬ (look g p).absent (o.col (num 0)) x (S (num 0)) := by
    intro e
    have f := matchesZero p₀ o.front.start (Env.Good.ok o.valid last)
      (Names.oldFits (lt_of_lt_of_le p₁ o.front.start)) e
    exact (verdict c g p v hi _).reject.clash
      ((fullEq (w := o) tbl hi left last (zero.later step).1).mpr f)
      ((verdict c g p v hi _).neg.stable step neq0)
  obtain ⟨w',o',mov,t,y,atY,path⟩ := reveal (k := 7) step p₁ atX may
  let D := atFixed c g p d r (beta (S (num 0))) (fun _ l f => Names.betaPush p₀ l f _)
  have old : atOld w' r (beta (S (num 0))) := D.cov mov one
  have endY : Env.At d b o'.arg i y := by rw [t.2.1]; exact atY
  have again : ¬ (look g p).absent (o'.col (num 0)) y (S (S (num 0))) := by
    intro e
    obtain ⟨z,m,_⟩ := Look.pathStep.mp
      (advance t atY (num_lt.mpr (by decide : 0 < 7)) path)
    have f := matchesOne pos o'.front.start (Env.Good.ok o'.valid endY) m e
    exact (verdict c g p v hi _).reject.clash
      ((fullEq (w := o') tbl hi right endY (old.later t).1).mpr f)
      ((verdict c g p v hi _).neg.stable t ((verdict c g p v hi _).neg.cov mov neq1))
  obtain ⟨w'',o'',mov',travel,z,atZ,long⟩ := reveal (k := 6) t pos atY again
  let N := (verdict c g p v hi (pathC i j k)).neg
  exact (verdict c g p v hi _).reject.clash
    (pathYes tbl logic lo ij ik jk atZ long travel)
    (N.stable travel (N.cov mov' (N.cov mov no)))

#print axioms pathYes
#print axioms collision
end LTF.TOP3.Command.Heredity.Expiry.Short
