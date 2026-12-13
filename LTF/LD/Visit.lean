import LTF.G.UnitCode
import LTF.D.Mark
import LTF.A.Model

/-! Adapted from LT3/Visit on integration/LT3, revision 9a6d1a9.
Kept local until both branches share this dependency.
 A syntactic support calculation for the constant reader.
Separate the substitutions so that the compiler need never compare
the full arithmetic edge expansions under two environments. -/
namespace LTF.LD.Root
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded (visit tests parameters visitTest walk edgeF samePrefix movedPrefix code)
open LTF.D.Internal (below fixesF fixBody two upTerm consT)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (actionSub familySub hitSub)
open LTF.D.Internal.Supply (hide column adjacent radix)

set_option maxRecDepth 4096
variable {n m : Nat}

private theorem edgeSub (s H T U V : Term n) (f : Laver.Arith.Sub n m) :
    (edgeF s H T U V).sub f = edgeF (s.sub f) (H.sub f) (T.sub f) (U.sub f) (V.sub f) := by
  simp only [edgeF, tests, List.foldr, column, adjacent, D.Internal.Supply.edge,
    below, Form.and, Form.ex, Form.sub, familySub, readSub, Laver.Arith.next,
    Term.sub, upTerm] <;> rfl

private theorem walkSub (s H T X C A : Term n) (f : Laver.Arith.Sub n m) :
    (walk s H T X C A).sub f = walk (s.sub f) (H.sub f) (T.sub f) (X.sub f)
      (C.sub f) (A.sub f) := by
  simp only [walk, tests, List.foldr, adjacent, below, Form.and, Form.ex, Form.sub,
    edgeSub, readSub, radix, Laver.Arith.next, Term.sub, upTerm] <;> rfl

private theorem testSub (s H T B O P c R w A C X : Term n) (f : Laver.Arith.Sub n m) :
    (visitTest s H T B O P c R w A C X).sub f = visitTest (s.sub f) (H.sub f)
      (T.sub f) (B.sub f) (O.sub f) (P.sub f) (c.sub f) (R.sub f) (w.sub f)
      (A.sub f) (C.sub f) (X.sub f) := by
  simp only [visitTest, tests, List.foldr, samePrefix, movedPrefix, fixesF, fixBody, two,
    below, Form.and, Form.ex, Form.sub, edgeSub, walkSub, readSub, actionSub, hitSub,
    Laver.Arith.next, Term.sub, upTerm] <;> rfl

private def clearInput : Laver.Arith.Sub 13 13 :=
  fun i => if i.val = 1 then .num 0 else .var i

theorem visitSub : visit.sub clearInput = visit := by
  simp only [visit, hide, tests, parameters, List.foldr, Form.ex, Form.and,
    Form.sub, testSub, I.Trial.read, A.Outer.tri_sub, readSub, radix,
    code, consT, Laver.Arith.next, Term.sub] <;> rfl

theorem visitChange {M : Type} [Ops M] (σ : Fin 11 → M) (t y v : M) :
    sat (ext t (ext y σ)) visit ↔ sat (ext t (ext v σ)) visit := by
  rw [← visitSub, sat_sub, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun f => sat f visit)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  unfold clearInput
  split <;> rfl

end LTF.LD.Root
