import LTF.TOP3.FullAlphabet
import LTF.TOP3.SquareSigns
import LTF.TOP3.UniqueTape
import LTF.TOP3.ExpiryImage

/-! Both signs are read at the same assigned pair. A raw edge
between admissible labels gives a positive membership test. -/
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

noncomputable abbrev verdict (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (v : M) (hi : lt d H) := CheckAt c.series (finite g p) v hi

abbrev Legal (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (v : M) (hi : lt d H) :=
  Logic d (Test.top (Point.frame c.series (Env.slots (finite g p) d)))
    (verdict c g p v hi) (Env.edit (finite g p) d).under

variable (tbl : Certified c g p v d) (high : lt d H)
include tbl high

theorem fullEq (lo : lt (equal i j) d)
    (a : Env.At d b w.arg i x) (b₁ : Env.At d b w.arg j y) :
    (verdict c g p v high (equal i j)).pos w ↔ Full p raw (w.col (num 0)) x y :=
  (Env.Square.eqSigns (α := alphabet c g p) tbl high lo w a b₁).1

theorem fullMem (lo : lt (Names.holds i j) d)
    (a : Env.At d b w.arg i x) (b₁ : Env.At d b w.arg j y) :
    ((verdict c g p v high (Names.holds i j)).pos w ↔
      presentIn p raw (w.col (num 0)) x y) ∧
    ((verdict c g p v high (Names.holds i j)).neg w ↔
      (contains g p).deny.holds (x,y) w.col) :=
  Env.Square.memSigns (α := alphabet c g p) tbl high lo w a b₁

theorem fullEdge (low : lt (Names.holds i j) d)
    (a : Env.At d b w.arg i x) (b₁ : Env.At d b w.arg j y)
    (hit : raw (w.col (num 0)) x y) :
    (verdict c g p v high (Names.holds i j)).pos w :=
  (fullMem (w := w) tbl high low a b₁).1.mpr (presentRaw g (oldOk g (Env.Good.ok w.valid b₁)) hit)

#print axioms fullEq
#print axioms fullMem
end LTF.TOP3.Command.Heredity.Expiry
