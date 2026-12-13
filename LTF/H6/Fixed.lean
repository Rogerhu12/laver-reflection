import LTF.H6.Batch
import LTF.H6.Atoms
import LTF.H6.Tower
import LTF.H6.TimeLower
import LTF.Endpoint.Remaining

/-! Uniform fixed data for the line and block consumers. -/
namespace LTF.H6
open Laver.Arith
open LTF.A.Model (S add num)
open LTF.F.Internal
open LTF.F.Joint.Decode (groups linked reading semanticCtx)
open LaverReflection (T F slot N plus both no arr eqn each someF less)

set_option maxRecDepth 4096

def q := Endpoint.q
def truth := Tower.bottom Tower.selector
def level := Tower.level Tower.selector

namespace Read
open Endpoint.Signs (World)
local infixr:55 " ⋏ₛ " => both
local infixr:45 " ⇒ₛ " => arr

/-- Block.fields hides z, the trial and its index. The name sign is
uniform over bottom interpretations at the prescribed prefix length.
This uniformity is a separate obligation at the beginning of the block. -/
def onNames (p : World → F) : F :=
  let i := plus (plus (slot 2) (N 323)) (plus (slot 0) (slot 1))
  each fun u =>
    (fun n => I.datum.trial.sub (Fin.cases (u n) (Fin.cases (i n)
      (fun j => slot (2 - j.val) n)))) ⇒ₛ p (worldAt (N 0))

open Endpoint.Signs (binds value assignment)
def positive (p v : T) : F :=
  fun n => Choice.positiveF Tower.selector (.num 0) (p n) (v n)

def residual (e k t : T) (matrix : Bool) : F :=
  someF fun b => someF fun c => someF fun d => someF fun p =>
    (fun n => A.Outer.instanceGraph (slot 0 n) (slot 1 n) (b n)) ⋏ₛ
    (fun n => Form.eq (b n) (B.Internal.pairT (t n) (c n))) ⋏ₛ
    eqn t (plus k d) ⋏ₛ
    (fun n => B.Internal.Horn.prov I.Translate.program
      (if matrix then B.Internal.nodeT 4 [c n,d n,p n]
       else B.Internal.nodeT 5 [k n,c n,d n,p n])) ⋏ₛ
    onNames (fun w => someF fun v =>
      binds e d v ⋏ₛ assignment w v ⋏ₛ positive p v)

/-- The free variable of the arithmetic natural-number template is 0. -/
def number (x : T) : F :=
  onNames fun w => w.dom x ⋏ₛ someF fun v =>
    value v (N 0) x ⋏ₛ assignment w v ⋏ₛ
      positive (N (B.ArithGraph.natural (m := 1) 0).body.code) v

end Read

/-- u has the fields cutoff, visited mask, positive mask, binder path.
The path is indexed by the number of unopened binders. -/
def block : Block.Data where
  continuation := Read.residual (slot 6) (slot 5) (slot 3) false 7
  number := Read.number (slot 8) 9
  selected := Read.residual (slot 5) (N 0) (slot 3) true 6
  path := (someF fun v => both (Endpoint.Signs.get (slot 6) (N 3) v)
    (Endpoint.Signs.get v (slot 9) (slot 10))) 11

/-- The selected group uses the same entry of the original list z.
Require the name in the path to represent the corresponding numeral. -/
def extra : Form 8 :=
  let j := slot 7
  let z := slot 6
  let u := slot 5
  let w := worldAt (N 0)
  (each fun t => each fun m =>
    arr (fun n => Form.eq (slot 0 n) (B.Internal.pairT (t n) (m n)))
      (arr (less j t) (each fun p => arr (Endpoint.Signs.get u (N 3) p)
        (each fun e => arr (Endpoint.Signs.get p (N 0) e)
          (each fun x => arr (Endpoint.Signs.get e j x)
            (each fun v => arr (Endpoint.Signs.get z j v)
              (w.same x (fun n => G.UnitPA.beta (v n))))))))) 8

def test : Form 8 := linked extra block
def candidate : Form 5 :=
  .and (.and I.datum.trial (.neg I.datum.hit)) (Valuation.allNames (groups test))

def r : I.Lines.Reading := reading candidate test truth level

/-- No line premise, no assumption that a record has been visited. -/
theorem equality : Proof [] ((F.Internal.skip r.truth).inst
    (B.Internal.nodeT 0 [.var 0,.var 0])) :=
  Choice.diagonalPA Tower.selector (N 0)

theorem strictAtTop : Proof [] (Choice.strictPair Tower.selector I.Lines.Reading.height) :=
  Choice.strictPairPA Tower.selector _

theorem down : r.Back := Tower.back Tower.budget
theorem base : r.Base := Tower.zero _
theorem backAt : Proof (Time.selected r) (G.Derivation.backward r.level) :=
  Tower.back Tower.budget
theorem baseAt : Proof (Time.selected r)
    (.imp (r.level.inst (.num 0)) (I.Lines.valid r.truth).lift) := Tower.zero _

theorem ready : Proof (Time.qualified r q)
    (.and (.ex (.and q.record (.and Endpoint.replies Endpoint.found))) a.represented) :=
  .pair (Time.response r) (Adjacent.represented stage _)

/-- The choice of the last level agrees with the adjacent levels
on all PA environments, including nonstandard m. -/
theorem sameHeight : Proof [] (.eq (Laver.Arith.next stage) I.Lines.Reading.height) := by
  apply I.consequence
  intro M _ _ ρ _
  change S (add (ρ 0) (num 2)) = add (ρ 0) (num 3)
  rw [A.Model.numeral 2,A.Model.add_succ]

/-- The old H5 level and count do not enter this call. Keep the
outstanding line proofs explicit at exactly their arithmetic contexts. -/
theorem consume
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx truth) (Block.beginBlock block))
    (one : Proof (semanticCtx truth) (Block.openBinder block))
    (endAt : Proof (semanticCtx truth) (Block.matrix block))
    (logic : Proof (Time.context r) (.imp (I.Lines.table truth).logic (I.Lines.valid truth)))
    (zf : Proof (Time.context r) (.imp (I.Lines.table truth).zf (I.Lines.valid truth)))
    (high : Proof (Time.selected r) (r.level.inst I.Lines.Reading.height))
    (mp : Proof (Time.context r) (.imp (I.Lines.table truth).mp (I.Lines.valid truth)))
    (gen : Proof (Time.context r) (.imp (I.Lines.table truth).gen (I.Lines.valid truth))) :
    PA (.imp ltSentence I.reflection) :=
  Time.lower candidate extra block truth level d cover beginning one endAt
    logic zf high backAt baseAt mp gen

open LTF.I.Direct (Recode independent implementation)

/-- Consumer type test using the independent formulas. -/
example (c : B.UpperInput) (hc : Recode independent implementation)
    (ic : Recode implementation independent)
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx truth) (Block.beginBlock block))
    (one : Proof (semanticCtx truth) (Block.openBinder block))
    (endAt : Proof (semanticCtx truth) (Block.matrix block))
    (logic : Proof (Time.context r) (.imp (I.Lines.table truth).logic (I.Lines.valid truth)))
    (zf : Proof (Time.context r) (.imp (I.Lines.table truth).zf (I.Lines.valid truth)))
    (high : Proof (Time.selected r) (r.level.inst I.Lines.Reading.height))
    (mp : Proof (Time.context r) (.imp (I.Lines.table truth).mp (I.Lines.valid truth)))
    (gen : Proof (Time.context r) (.imp (I.Lines.table truth).gen (I.Lines.valid truth))) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) := by
  have h : I.target := .pair (consume d cover beginning one endAt logic zf high mp gen)
    (I.upperFromZF ⟨c⟩)
  exact (I.Direct.target_iff H.formation H.substitution hc H.readTruth
    A.Direct.formation A.Direct.substitution ic H.readTruthRev).mp h

#print axioms ready
#print axioms equality
#print axioms strictAtTop
#print axioms backAt
#print axioms consume
end LTF.H6
