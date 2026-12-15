import LTF.TOP2.BranchHorizonSigns

/-!
# Acyclicity on the first infinite block at every positive index

The argument applies to the membership command on the actual
assignment. All offsets and the observation index are internal.
-/
namespace LTF.TOP3.Command.Relative.Horizon

open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
open Names (Ok Fits fits_iff ordFits beta)
open LTF.H6.Names (ord comparable mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j i n N m r u v a b x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {rank : M → M}

variable {X : M} {c : Chain T h H l X}
variable (p : Env.Finite P b) (R : Rows P raw)
  (base : Original P raw rank) (support : Look.Support P raw rank)
  (down : Down P raw) (A : Look P raw)


theorem includes (J : Ladder c.series R (profile c p R base support down A) m)
    (q : le i m) (high : lt (num 0) i) (e : Seen c.series (spanSize i) C)
    (ox : P.ok (C (num 0)) x) (oy : P.ok (C (num 0)) y)
    (yes : (J.level i).holds (x,y) C) :
    (finer p R base support down A).holds (x,y) C := by
  have test := ((J.law q e ox oy).mp yes).1
  exact ⟨test.1,test.2 high⟩

theorem safe (J : Ladder c.series R (profile c p R base support down A) m)
    (q : le i m) (high : lt (num 0) i) (e : Seen c.series (spanSize i) C)
    (pos : lt (num 1) h) (fit : Fits (C (num 0)) a) :
    ¬ (J.mem i).holds (first a,first a) C := by
  have front := (e.front (J.low q)).cut (room high)
  have old := (base.first.mpr (visible front pos fit)).1
  apply noLoop p R base support down A front pos fit (E := J.level i)
  intro y edge eq
  exact includes p R base support down A J q high e old (R.member old edge) eq

#print axioms safe
end LTF.TOP3.Command.Relative.Horizon


namespace LTF.TOP3.Command.Age.Matrix.Enriched
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Graded)
open Heredity.Expiry (finite restrictedRows restrictedOrigin restrictedSupport restrictedDown look)
open Relative (spanSize)
open Relative.Horizon (first Ladder safe)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X a b i j k x y d K B v : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}
  {c : Chain T h H l X} {g : Graded P raw rank s} {p : Env.Finite P b}
  {J : Ladder c.series (restrictedRows g p) (actualSeed c g p) (S K)} {U : M → M → Prop}
  {w : StateAt c.series (Env.slots (finite g p) d) K j}

theorem Book.firstBlock (book : Book J U)
    (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
      K (spanSize (S K)) B v d)
    (pos : lt (num 1) h) (low : lt (LTF.H.pack 1 [x,y]) d)
    (index : Index w i) (high : lt (num 0) i)
    (left : Env.At d b w.1.arg x (first a)) (right : Env.At d b w.1.arg y (first a))
    (fit : Names.Fits (w.1.col (num 0)) a) :
    ¬ Positive B v (LTF.H.pack 1 [x,y]) w := by
  intro yes
  have q := le_trans (indexBound index) (le_of_lt (lt_succ_self _))
  exact safe (finite g p) (restrictedRows g p) (restrictedOrigin g p) (restrictedSupport g p)
    (fun h u l z e => restrictedDown g p h u l z e) (look g p) J q high
    (sight (w := w) (J.low q)) pos fit ((book.memHere f low index left right).mp yes)

#print axioms Book.firstBlock
end LTF.TOP3.Command.Age.Matrix.Enriched
