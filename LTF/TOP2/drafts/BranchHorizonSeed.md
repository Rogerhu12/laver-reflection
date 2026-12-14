import LTF.TOP2.BranchHorizonMark

/-!
# Refinements of the initial comparisons

An observation at index i has precisely the width of that index.
An observation may include any number of arithmetic tests. Each
must be stable under restricting the index and admit a proof of
transitivity through an arbitrary third label in two steps.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

open Assembly (Reads)

structure Seed (L : Series T h H l) (P : Slots T h M) where
  test : ∀ i, Relation P (spanSize i)
  bits : M → M → Prop
  dp : Definable₂ bits
  read : ∀ i, le (spanSize i) H → Reads L (test i) (bits i)
  restrict : ∀ {i k C x y}, le k i → (test i).holds (x,y) C → (test k).holds (x,y) C
  refl : ∀ {i C x}, Front s h (spanSize i) C → P.ok (C (num 0)) x → (test i).holds (x,x) C
  symm : ∀ {i C x y}, (test i).holds (x,y) C → (test i).holds (y,x) C
  after : ∀ {i C D n x y z}, le (spanSize i) H → Trace L (S (S n)) C D →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y → P.ok (C (num 0)) z →
    (test i).holds (x,y) C → (test i).holds (y,z) C → (test i).holds (x,z) D

def profile (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    {rank : M → M} (base : Heredity.Original P raw rank) (support : Look.Support P raw rank)
    (down : Down P raw) (A : Look P raw) : Seed c.series P where
  test := observe p R base support down A
  bits := markAt c.series A
  dp := markDef c p R A
  read i hi := markRead p R base support down A c.series (i := i) hi
  restrict h e := ⟨e.1,fun l => e.2 (lt_of_lt_of_le l h)⟩
  refl f a := ⟨A.refl (f.cut (spanStart _)) a,fun l n =>
    sameRefl (second (inspect p R base support down A n)) (f.cut (room l)) a⟩
  symm e := ⟨A.symm e.1,fun l n =>
    sameSymm (second (inspect p R base support down A n)) (e.2 l n)⟩
  after hi e a b d f g := ⟨A.after e (le_trans (spanStart _) hi) a b d f.1 g.1,
    fun l n => sameAfter (A := second (inspect p R base support down A n))
      e (le_trans (room l) hi) a b d (f.2 l n) (g.2 l n)⟩

structure Ladder (L : Series T h H l) (R : Rows P raw) (F : Seed L P) (m : M) where
  high : lt (spanSize m) H
  level : ∀ i, Relation P (spanSize i)
  law : ∀ {i C x y}, le i m → Seen L (spanSize i) C →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    ((level i).holds (x,y) C ↔ (F.test i).holds (x,y) C ∧
      ∀ k, lt k i → (same (through R (level k))).holds (x,y) C)

#print axioms profile
end LTF.TOP3.Command.Relative.Horizon

