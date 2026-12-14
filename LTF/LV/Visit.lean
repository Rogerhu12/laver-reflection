import LTF.Endpoint.Fixed
import LTF.D.EdgeRead

/-! The constant-test visit reads the time, record and trial. Replacing the
member in slot 1 leaves the visit unchanged. The range test is separate. -/
namespace LTF.LV
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded
open LTF.D.Internal
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (actionSub familySub)

set_option maxRecDepth 4096
variable {n m : Nat}

private theorem consTest (p : Form n) (ps : List (Form n)) :
    tests (p :: ps) = .and p (tests ps) := rfl

private theorem nilTest : (tests [] : Form n) = .eq (.num 0) (.num 0) := rfl

private theorem edgeSub (s H N U V : Term n) (σ : Laver.Arith.Sub n m) :
    (edgeF s H N U V).sub σ =
      edgeF (s.sub σ) (H.sub σ) (N.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [edgeF, consTest, nilTest, Supply.edge, Supply.column, Supply.adjacent,
    below, Form.and, Form.ex, Form.sub, familySub, readSub, Term.sub, upTerm,
    Laver.Arith.next] <;> rfl

private theorem walkSub (s H N S C T : Term n) (σ : Laver.Arith.Sub n m) :
    (walk s H N S C T).sub σ =
      walk (s.sub σ) (H.sub σ) (N.sub σ) (S.sub σ) (C.sub σ) (T.sub σ) := by
  simp only [walk, consTest, nilTest, Supply.radix, Supply.adjacent, below,
    Form.and, Form.ex, Form.sub, edgeSub, readSub, Term.sub, upTerm,
    Laver.Arith.next] <;> rfl

private theorem visitTestSub (s H N B O P c T w A C S : Term n) (σ : Laver.Arith.Sub n m) :
    (visitTest s H N B O P c T w A C S).sub σ =
      visitTest (s.sub σ) (H.sub σ) (N.sub σ) (B.sub σ) (O.sub σ) (P.sub σ)
        (c.sub σ) (T.sub σ) (w.sub σ) (A.sub σ) (C.sub σ) (S.sub σ) := by
  simp only [visitTest, consTest, nilTest, samePrefix, movedPrefix, hitF, fixesF,
    fixBody, below, Form.and, Form.ex, Form.sub, edgeSub, walkSub, readSub,
    actionSub, Term.sub, upTerm, two, Laver.Arith.next] <;> rfl

private def wipe : Laver.Arith.Sub 13 13 :=
  Fin.cases (.var 0) (Fin.cases (.num 0) (fun i => .var i.succ.succ))

private theorem eraseVisit : visit.sub wipe = visit := by
  simp only [visit, Supply.hide, consTest, nilTest, parameters, code, consT,
    Form.and, Form.ex, Form.sub, visitTestSub, readSub, I.Trial.read, A.Outer.tri_sub,
    Term.sub, Supply.radix, Laver.Arith.next] <;> rfl

theorem visit_change {M : Type} [Ops M] (σ : Fin 11 → M) (t y v : M) :
    sat (ext t (ext y σ)) visit ↔ sat (ext t (ext v σ)) visit := by
  have same (a : M) : sat (ext t (ext a σ)) visit ↔ sat (ext t (ext (num 0) σ)) visit := by
    have s := sat_sub (ext t (ext a σ)) wipe visit
    rw [eraseVisit] at s
    apply s.trans
    apply Iff.of_eq
    apply congrArg (fun τ => sat τ visit)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  exact (same y).trans (same v).symm

end LTF.LV
