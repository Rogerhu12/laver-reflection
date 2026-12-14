import LTF.TOP3.LookCheck

/-! Every index of the actual comparison table respects matching
representatives, including both arguments of membership and their
negative readings. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}
open Relative (Seen Scale spanSize spanStep spanStart)
variable {H L N : M} {Srs : Series T h H L}

variable {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {X : M} {c : Chain T h H L X}
  {J : Scale c.series R K N}

theorem agreesLevels (coded : J.Readable) (lo : le n N) :
    Agrees g p c.series (J.level n) := by
  obtain ⟨U,d,table⟩ := coded
  have f (i : M) (q : le i N) :=
    respectsIff (U := U) J q (fun a b => table q a b)
  apply (f n lo).mp
  suffices le n N → respectsAt g p c.series U n from this lo
  apply strong_induction_on n (respectsDef g p c d)
  intro i ih q
  apply (f i q).mpr
  apply agreesStep J q
  intro j l
  have e := le_trans (le_of_lt l) q
  intro C x y a b hi seen one two
  exact (f j e).mp (ih j l e) hi seen one two

theorem agreesEdges (coded : J.Readable) (lo : le n N) :
    Agrees g p c.series (J.mem n) := by
  intro C x y a b hi seen one two
  exact (agreesLevels coded lo).through R hi seen one two

theorem linkedEqual (coded : J.Readable) (lo : le n N)
    (f : Seen c.series (spanSize n) C) (a : Linked g p (C (num 0)) x y) :
    (J.level n).holds (x,y) C :=
  (agreesLevels coded lo (J.low lo) f (linkedSelf a.left) a).mp (J.refl lo f a.left)

#print axioms agreesLevels
#print axioms linkedEqual
end LTF.TOP3.Command.Heredity.Expiry
