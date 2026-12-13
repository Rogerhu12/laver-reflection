import LTF.F.Prefix
import LTF.F.Strong

/-! Split the assignment into the numeric slots and the other names.
The number list is ordered with witnesses first. Its entries can still
be arbitrary until their tests have been selected. -/
namespace LTF.F.Internal.Valuation
open Laver.Arith
variable {n : Nat} {Γ : Context n}

/-- Exchange the two adjacent existential slots. -/
def exchange (n : Nat) : Sub (n+2) (n+2) :=
  Fin.cases (motive := fun _ => Term (n+2)) (.var 1)
    (Fin.cases (motive := fun _ => Term (n+2)) (.var 0) (fun j => .var j.succ.succ))

def weakenTwo (p : Form (n+2)) : Form (n+4) :=
  (p.sub (Sub.shift n).up.up).sub (Sub.shift (n+1)).up.up

theorem instantiate (p : Form (n+2)) :
    ((weakenTwo (p.sub (exchange n))).sub (Sub.plug (.var 0 : Term (n+2))).up).inst
      (.var 1) = p := by
  unfold weakenTwo Form.inst
  rw [Trace.twice, Trace.twice, Trace.twice, Trace.twice]
  have aux (s : Sub (n+2) (n+2)) (e : ∀ i, s i = .var i) : p.sub s = p := by
    have he : s = Code.ids := funext e
    rw [he, Code.identity]
  apply aux
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem swap (p : Form (n+2)) (h : Proof Γ (.ex (.ex p))) :
    Proof Γ (.ex (.ex (p.sub (exchange n)))) := by
  apply Proof.exE h
  apply Proof.exE (Proof.here (.ex p) (raiseCtx Γ))
  change Proof _ (.ex (.ex (weakenTwo (p.sub (exchange n)))))
  apply Proof.exI (.var 0)
  apply Proof.exI (.var 1)
  change Proof _ (((weakenTwo (p.sub (exchange n))).sub (Sub.plug (.var 0 : Term (n+2))).up).inst (.var 1))
  rw [instantiate]
  exact .here _ _

/-- The test slots are (j,z,u,r,i,d,a,b), with z the trial values
of the numerical names and u all remaining names and histories. -/
def passes (test : Form 8) : Form 7 := .all (.imp (.lt (.var 0) (.var 4)) test)
def numeric (test : Form 8) : Form 6 := .ex ((passes test).sub (exchange 5))
def allNames (test : Form 8) : Form 5 := .ex (.ex (passes test))

def diagram (item : Form 5) (test : Form 8) (P : Payload.Pieces) : Triple.Diagram :=
  ⟨item, allNames test, Prefix.enough, numeric test, P.suffixes, P.reading⟩

/-- Reorder the *same* two names after the trial has been chosen.
Neither the length nor any trial slot is specialized in this proof. -/
theorem readList {Δ : Context 3} (D : Triple) (item : Form 5)
    (test : Form 8) (P : Payload.Pieces) :
    Proof Δ (.all (.all (.imp (D.finalAt (diagram item test P)) (.ex (numeric test))))) := by
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  have both := (Proof.here (D.finalAt (diagram item test P))
    (raiseCtx (raiseCtx Δ))).snd.snd
  exact swap (passes test) both

theorem empty {Δ : Context 3} (zero : Prefix.ZeroRule) (test : Form 8) :
    Proof Δ (.all ((allNames test).sub (Sub.plug (.num 0 : Term 3)).up)) := by
  apply Proof.gen
  apply Proof.exI (.num 0)
  apply Proof.exI (.num 0)
  apply Proof.gen
  apply Proof.intro
  apply Proof.reductio (q := .lt (.var 0) (.num 0))
  · exact (Proof.here (.lt (.var 0) (.num 0)) _).more _
  · exact zero _

theorem start {Δ : Context 3} (D : Triple) (item : Form 5)
    (test : Form 8) (P : Payload.Pieces) (zero : Prefix.ZeroRule)
    (bad : Proof Δ D.fails) :
    Proof Δ (D.batch (diagram item test P)).init := by
  have e := empty (Δ := Δ) zero test
  let s := (Sub.plug (.num 0 : Term 3)).up
  let failure := Form.and D.trial (.neg D.hit)
  have hf : Proof Δ (.ex (failure.sub s)) := bad.spec (.num 0)
  have introTest : Proof Δ
      (.all (.imp (failure.sub s) (.and (failure.sub s) ((allNames test).sub s)))) :=
    .gen (.intro (.pair (.here _ _) (e.fresh.more _)))
  exact (Payload.mapEx introTest).mp hf

/-- Parameter j has an active chain up through its value t. The guard
ranges over every valid reading of the parameter table. An absent slot
must also be guarded in the cell relation. -/
def active (entry : Form 8) : Form 8 :=
  .all (.imp (skip entry) (.neg (.lt (.var 0) (.var 1))))

def chain (entry : Form 8) (cell : Form 9) : Trace.Chain 7 :=
  ⟨active entry, cell⟩

def SuccRule : Prop := ∀ {m} {Δ : Context m} {a b : Term m},
  Proof Δ (.lt a b) → Proof Δ (.lt a (Laver.Arith.next b))

theorem activeStep (entry : Form 8) :
    (active entry).sub (succSub 7) =
    .all (.imp (skip entry) (.neg (.lt (.var 0) (Laver.Arith.next (.var 1))))) := by
  have e : (skip entry).sub (succSub 7).up = skip entry := by
    unfold skip
    rw [Trace.twice, Trace.composeUp] <;> rfl
  change Form.all (.imp ((skip entry).sub (succSub 7).up)
    (.neg (.lt (.var 0) (Laver.Arith.next (.var 1))))) = _
  rw [e]

theorem down {Δ : Context 6} (entry : Form 8) (cell : Form 9) (step : SuccRule) :
    Proof Δ (.all (chain entry cell).down) := by
  change Proof Δ (.all (.all (.imp ((active entry).sub (succSub 7)) (active entry))))
  rw [activeStep]
  let p : Form 8 := .all (.imp (skip entry)
    (.neg (.lt (.var 0) (Laver.Arith.next (.var 1)))))
  have prev := (Proof.here p (raiseCtx (raiseCtx Δ))).fresh
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  apply Proof.negI (q := .lt (.var 0) (Laver.Arith.next (.var 1)))
  · exact step (.here _ _)
  · exact ((prev.more (skip entry)).mp (.here _ _)).more _

#check down
#print axioms down
#check readList
#print axioms instantiate
#print axioms swap
#print axioms readList
#print axioms start
end LTF.F.Internal.Valuation
