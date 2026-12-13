import LTF.D.Extension
import LTF.D.Preserve

/-! The induction invariant allows the storage base to exceed the
level of the current table. In the final instance they agree. -/
namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var pow)
open LTF.D.Internal.Step (C entrySub valid validSub)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Projection (valueSub)

variable {n m : Nat}

def crossing (d B s M i x y : Term n) :=
  Form.and (readF d B i x) (.and (readF d B (Laver.Arith.next i) y)
    (actionF s M (num 1) x y))

def destination (d B s M i x : Term n) :=
  Form.ex (crossing d.lift B.lift s.lift M.lift i.lift x.lift (var 0))

def hop (d B s M i : Term n) :=
  Form.ex (destination d.lift B.lift s.lift M.lift i.lift (var 0))

def walk (d B s M k : Term n) :=
  Form.and (readF d B (num 0) (num 0)) (below k (hop d.lift B.lift s.lift M.lift (var 0)))

def route (d s M k B x : Term n) :=
  Form.and (.lt B (pow d (Laver.Arith.next k)))
    (.and (walk d B s M k) (.and (readF d B k x) (.lt x s)))

def ends (d s M k B : Term n) :=
  Form.ex (route d.lift s.lift M.lift k.lift B.lift (var 0))

def path (d s M k : Term n) :=
  Form.ex (ends d.lift s.lift M.lift k.lift (var 0))

def stage (k s M : Term n) :=
  Form.and (tableOK s M) (.all (.imp (.neg (.lt (var 0) s.lift))
    (path (var 0) s.lift M.lift k.lift)))

def level (k s : Term n) := Form.ex (stage k.lift s.lift (var 0))
def reachable (k : Term n) := Form.ex (level k.lift (var 0))

theorem actionSub (s M x y : Term n) (σ : Laver.Arith.Sub n m) :
    (actionF s M (num 1) x y).sub σ =
    actionF (s.sub σ) (M.sub σ) (num 1) (x.sub σ) (y.sub σ) := by
  change (Form.and (.lt x s) (.ex (.and (C (two s.lift) M.lift (num 1) (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))))).sub σ = _
  simp only [Form.and, Form.ex, Form.sub, entrySub, valueSub, Term.sub, upTerm, two] <;> rfl

theorem okSub (s M : Term n) (σ : Laver.Arith.Sub n m) :
    (tableOK s M).sub σ = tableOK (s.sub σ) (M.sub σ) := by
  change (Form.and (.lt (num 0) s) (.and (.lt (num 1) (two s))
    (.and (.lt M (pow (Laver.Arith.next (two s)) (.mul (two s) (two s))))
      (valid (two s) M)))).sub σ = _
  simp only [Form.and, Form.sub, validSub, Term.sub, Laver.Arith.next, two] <;> rfl

theorem crossingSub (d B s M i x y : Term n) (σ : Laver.Arith.Sub n m) :
    (crossing d B s M i x y).sub σ =
      crossing (d.sub σ) (B.sub σ) (s.sub σ) (M.sub σ) (i.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [crossing, readSub, actionSub, Form.and, Form.sub, Term.sub, Laver.Arith.next] <;> rfl

theorem destinationSub (d B s M i x : Term n) (σ : Laver.Arith.Sub n m) :
    (destination d B s M i x).sub σ =
      destination (d.sub σ) (B.sub σ) (s.sub σ) (M.sub σ) (i.sub σ) (x.sub σ) := by
  simp only [destination, crossingSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem hopSub (d B s M i : Term n) (σ : Laver.Arith.Sub n m) :
    (hop d B s M i).sub σ =
      hop (d.sub σ) (B.sub σ) (s.sub σ) (M.sub σ) (i.sub σ) := by
  simp only [hop, destinationSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem walkSub (d B s M k : Term n) (σ : Laver.Arith.Sub n m) :
    (walk d B s M k).sub σ =
      walk (d.sub σ) (B.sub σ) (s.sub σ) (M.sub σ) (k.sub σ) := by
  simp only [walk, below, hopSub, readSub, Form.and, Form.sub, Term.sub, upTerm] <;> rfl

theorem routeSub (d s M k B x : Term n) (σ : Laver.Arith.Sub n m) :
    (route d s M k B x).sub σ =
      route (d.sub σ) (s.sub σ) (M.sub σ) (k.sub σ) (B.sub σ) (x.sub σ) := by
  simp only [route, walkSub, readSub, Form.and, Form.sub, Term.sub, Laver.Arith.next] <;> rfl

theorem endsSub (d s M k B : Term n) (σ : Laver.Arith.Sub n m) :
    (ends d s M k B).sub σ =
      ends (d.sub σ) (s.sub σ) (M.sub σ) (k.sub σ) (B.sub σ) := by
  simp only [ends, routeSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem pathSub (d s M k : Term n) (σ : Laver.Arith.Sub n m) :
    (path d s M k).sub σ =
      path (d.sub σ) (s.sub σ) (M.sub σ) (k.sub σ) := by
  simp only [path, endsSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem stageSub (k s M : Term n) (σ : Laver.Arith.Sub n m) :
    (stage k s M).sub σ =
      stage (k.sub σ) (s.sub σ) (M.sub σ) := by
  simp only [stage, pathSub, okSub, Form.and, Form.sub, Term.sub, upTerm] <;> rfl

theorem levelSub (k s : Term n) (σ : Laver.Arith.Sub n m) :
    (level k s).sub σ =
      level (k.sub σ) (s.sub σ) := by
  simp only [level, stageSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem reachableSub (k : Term n) (σ : Laver.Arith.Sub n m) :
    (reachable k).sub σ =
      reachable (k.sub σ) := by
  simp only [reachable, levelSub, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem orbitEq (k s M B : Term n) : walk s B s M k = Supply.orbit k s M B := by rfl

end LTF.D.Internal.Path
