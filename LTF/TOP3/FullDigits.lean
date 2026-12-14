import LTF.TOP3.FullNumber
import LTF.TOP3.FullSigns

/-! Both coordinates of an atom may be nonliteral representatives.
A negative read rules out the positive read in every allowed row. -/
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


open Names (Ok beta)
variable {U V : M}

def Numerical (p : Env.Finite P b) (raw : Tri M) (U x n : M) :=
  Ok s U (beta n) ∧ Full p raw U x (beta n)

theorem Numerical.move (G : Graded P raw rank s)
    (pos : lt (num 0) h) (l : le h U) (t : Numerical p raw U x n)
    (row : Row T h j) (q : lt (T.action j U) s) :
    Numerical p raw (T.action j U) (P.push j x) n := by
  have ge := T.act_ge (le_of_lt t.1.1) j
  have e := Full.act G t.2 row q
  rw [G.base.step t.1 row q,Names.betaPush pos (lt_of_le_of_lt l t.1.1) row] at e
  exact ⟨⟨q,t.1.2.mono ge ge⟩,e⟩

theorem Numerical.raise (G : Graded P raw rank s)
    (t : Numerical p raw U x n) (l : le U V) (v : lt V s) : Numerical p raw V x n :=
  ⟨⟨v,t.1.2.mono l l⟩,Full.raise G t.2 l v⟩

theorem Numerical.equalAt (G : Graded P raw rank s)
    (base : le h s) (a : Numerical p raw U x n) (b : Numerical p raw U y m) :
    Full p raw U x y ↔ n = m := by
  refine ⟨fun e => numeralUnique G base a.1 b.1 a.2 (Full.chain G e b.2),?_⟩
  rintro rfl
  exact Full.chain G a.2 (Full.rev G b.2)

variable (tbl : Certified c g p v d) (high : lt d H)
include tbl high

theorem numeralEq (pos : lt (num 0) h) (two : le (S (S (num 0))) H)
    (lo : lt (equal i j) d) (f : Env.At d b w.arg i x) (r : Env.At d b w.arg j y)
    (a : Numerical p raw (w.col (num 0)) x n) (b₁ : Numerical p raw (w.col (num 0)) y m) :
    ((verdict c g p v high (equal i j)).pos w ↔ n = m) ∧
    (n ≠ m → (verdict c g p v high (equal i j)).neg w) := by
  refine ⟨(fullEq (w := w) tbl high lo f r).trans
    (Numerical.equalAt g w.front.base a b₁),?_⟩
  intro ne
  apply ((Env.Square.eqSigns (α := alphabet c g p) tbl high lo w f r).2).mpr
  intro z row lim yes
  have small := ((w.front.cut two).map lim).bound (zero_le _)
  exact ne ((Numerical.equalAt g w.front.base
    (Numerical.move g pos w.front.start a row small)
    (Numerical.move g pos w.front.start b₁ row small)).mp yes)

theorem numeralMem (pos : lt (num 0) h) (two : le (S (S (num 0))) H)
    (lo : lt (Names.holds i j) d) (f : Env.At d b w.arg i x) (r : Env.At d b w.arg j y)
    (a : Numerical p raw (w.col (num 0)) x n) (b₁ : Numerical p raw (w.col (num 0)) y m) :
    ((verdict c g p v high (Names.holds i j)).pos w ↔ lt n m) ∧
    (¬ lt n m → (verdict c g p v high (Names.holds i j)).neg w) := by
  have read := fullMem (w := w) tbl high lo f r
  refine ⟨read.1.trans (presentedBelow g w.front.base a.1 b₁.1 a.2 b₁.2),?_⟩
  intro ne
  apply read.2.mpr
  intro z row lim yes
  have small := ((w.front.cut two).map lim).bound (zero_le _)
  have u := Numerical.move g pos w.front.start a row small
  have t := Numerical.move g pos w.front.start b₁ row small
  exact ne ((presentedBelow g w.front.base u.1 t.1 u.2 t.2).mp yes)

#print axioms numeralEq
#print axioms numeralMem
end LTF.TOP3.Command.Heredity.Expiry
