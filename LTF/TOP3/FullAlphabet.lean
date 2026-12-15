import LTF.TOP3.FullAtoms
import LTF.TOP3.SquareTable

/-! Matching and membership in a matched representative give a
single binary alphabet. Both tests refer to the same assignment
and the same coordinate at every table address. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


def alphabet (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b) :
    Env.Square.Alphabet c.series (finite g p) (agrees g p) (contains g p) where
  eq := observed c.series (Full p raw)
  mem := observed c.series (presentIn p raw)
  eqDef := observedDef c (fullDef g p)
  memDef := observedDef c (presentDef g p)
  eqDisplay := fun w => observedAt c.series _ w
  memDisplay := fun w => observedAt c.series _ w
  self := fun _ o => fullSelf g p (oldOk g o)
  symm := by
    intro C x y _ _ _ a
    change Full p raw (C (num 0)) x y at a
    exact Full.rev g a
  eqCongr := by
    intro C x y u z f _ _ _ _ a b t
    change Full p raw (C (num 0)) x u at a
    change Full p raw (C (num 0)) y z at b
    change Full p raw (C (num 0)) x y at t
    change Full p raw (C (num 0)) u z
    exact Full.chain g (Full.rev g a) (Full.chain g t b)
  memCongr := by
    intro C x y u z f _ _ _ _ a b t
    change Full p raw (C (num 0)) x u at a
    change Full p raw (C (num 0)) y z at b
    change presentIn p raw (C (num 0)) x y at t
    change presentIn p raw (C (num 0)) u z
    exact presentCongr g f.base a b t

abbrev Certified (c : Chain T h H l X) (g : Graded P raw rank m) (p : Env.Finite P b)
    (v d : M) :=
  Good c.series (Env.edit (finite g p) d) ((alphabet c g p).table d) v d

theorem written (c : Chain T h H l X) (g : Graded P raw rank m)
    (p : Env.Finite P b) (hi : lt d H) :
    ∃ v, Certified c g p v d ∧
      Logic d (Test.top (Point.frame c.series (Env.slots (finite g p) d)))
        (tests c.series (Env.slots (finite g p) d) v hi)
        (Env.edit (finite g p) d).under :=
  Env.Square.build c (alphabet c g p) (succ_le_of_lt (lt_of_le_of_lt (zero_le _) hi)) hi

#print axioms written
end LTF.TOP3.Command.Heredity.Expiry
