import LTF.Endpoint.Fixed
import LTF.D.Allocate
import LTF.D.Mark

/-! Use the componentwise substitution equations of LA6.Erase
(e339290) for the two projections used by the initial reading. -/
namespace LTF.LA5.Erase
open Laver.Arith
open LTF.G.UnitPA.Coded
open LTF.D.Internal (below fixesF fixBody upTerm)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (edgeSub hitSub actionSub)
open LTF.D.Internal.Supply (hide column adjacent radix)

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {n m : Nat}

private theorem read (r i x : Term n) (σ : Laver.Arith.Sub n m) :
    (I.Trial.read r i x).sub σ = I.Trial.read (r.sub σ) (i.sub σ) (x.sub σ) :=
  A.Outer.tri_sub ..

private theorem edgeTest (s h t x y : Term n) (σ : Laver.Arith.Sub n m) :
    (edgeF s h t x y).sub σ =
      edgeF (s.sub σ) (h.sub σ) (t.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [edgeF,tests,List.foldr,Form.and,Form.ex,column,adjacent,below,
    Form.sub,readSub,edgeSub,Laver.Arith.next,Term.sub,upTerm] <;> rfl

private theorem walkTest (s h t a b c : Term n) (σ : Laver.Arith.Sub n m) :
    (walk s h t a b c).sub σ =
      walk (s.sub σ) (h.sub σ) (t.sub σ) (a.sub σ) (b.sub σ) (c.sub σ) := by
  simp only [walk,tests,List.foldr,Form.and,Form.ex,adjacent,below,radix,
    Form.sub,readSub,edgeTest,Laver.Arith.next,Term.sub,upTerm] <;> rfl

private theorem test (s h t b o p c u w a v z : Term n) (σ : Laver.Arith.Sub n m) :
    (visitTest s h t b o p c u w a v z).sub σ = visitTest
      (s.sub σ) (h.sub σ) (t.sub σ) (b.sub σ) (o.sub σ) (p.sub σ) (c.sub σ)
      (u.sub σ) (w.sub σ) (a.sub σ) (v.sub σ) (z.sub σ) := by
  simp only [visitTest,tests,List.foldr,Form.and,Form.ex,fixesF,fixBody,below,
    movedPrefix,samePrefix,Form.sub,readSub,actionSub,edgeTest,walkTest,hitSub,
    D.Internal.two,Laver.Arith.next,Term.sub,upTerm] <;> rfl

def del : Laver.Arith.Sub 13 13 := Fin.cases (.var 0)
  (Fin.cases (.num 0) (fun i => .var i.succ.succ))

theorem fixed : visit = visit.sub del := by
  simp only [visit, hide, tests, List.foldr, parameters, Form.ex, Form.and,
    Form.sub, code, D.Internal.consT, read, readSub, test, radix, Laver.Arith.next,
    Term.sub] <;> rfl

theorem path (s t p j x y : Term n) (σ : Laver.Arith.Sub n m) :
    (orbit s t p j x y).sub σ =
      orbit (s.sub σ) (t.sub σ) (p.sub σ) (j.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [orbit, tests, List.foldr, Form.ex, Form.and, below, adjacent, Form.sub,
    actionSub,readSub,Laver.Arith.next,Term.sub,upTerm] <;> rfl

theorem cell (a b : Term n) (σ : Laver.Arith.Sub n m) :
    (cellBelow a b).sub σ = cellBelow (a.sub σ) (b.sub σ) := by
  simp only [cellBelow, Form.ex, Form.and, Form.sub, D.Internal.consT, read, Term.sub,
    upTerm] <;> rfl

end LTF.LA5.Erase

namespace LTF.LA5
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded (visit)
variable {M : Type} [Ops M]

theorem sameVisit (ρ : Fin 11 → M) (t x y : M) :
    sat (ext t (ext x ρ)) visit → sat (ext t (ext y ρ)) visit := by
  let del : Laver.Arith.Sub 13 13 := Fin.cases (.var 0)
    (Fin.cases (.num 0) (fun i => .var i.succ.succ))
  have fixed : visit = visit.sub del := Erase.fixed
  rw [fixed, sat_sub, sat_sub]
  have e : (fun i => val (ext t (ext x ρ)) (del i)) =
      (fun i => val (ext t (ext y ρ)) (del i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [e]
  exact id

end LTF.LA5
