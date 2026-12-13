import LTF.F.Uniform

/-! Three separate universal quantifiers. All proofs in this file are
derivations in the outer natural deduction system. -/
namespace LTF.F.Internal
open Laver.Arith

variable {n : Nat} {Γ : Context n}

/-- Project an existential graph without changing its witness. -/
theorem projectExists (a b : Form (n+1)) :
    Proof Γ (.imp (.ex (.and a b)) (.ex b)) := by
  apply Proof.intro
  apply Proof.negI (q := .all (.neg (.and a b)))
  · apply Proof.gen
    apply Proof.negI (q := b)
    · exact (Proof.here (.and a b) _).snd
    · exact (Proof.fresh (Proof.here (.all (.neg b)) (.ex (.and a b) :: Γ))).more _
  · exact (Proof.here (.ex (.and a b)) Γ).more _

/-- The two extra slots are a trial realization and a length.
The first slot of payload is a full assignment, including the original
parameter tail. Only its initial existential segment is bounded. -/
structure Triple where
  shape : Form 3
  checked : Form 3
  payload : Form 4
  trial : Form 5
  bound : Form 6

namespace Triple
variable (D : Triple)

def accepted : Form 3 := Form.and D.shape D.checked
def truth : Form 3 := Form.ex D.payload
def rfn : Form 0 := .all (.all (.all (.imp D.accepted D.truth)))
def hit : Form 5 := .ex (.and D.bound (skip (skip D.payload)))
def fails : Form 3 := .all (.ex (.and D.trial (.neg D.hit)))
def supply : Form 0 := .imp ltSentence (.all (.all (.all (.all (.ex D.trial)))))
def context : Context 3 := [D.accepted, ltSentence.lift.lift.lift]
def counter : Context 3 := D.fails :: D.context

theorem forget {Δ : Context 3} :
    Proof Δ (.all (.all (.imp D.hit D.truth.lift.lift))) :=
  .gen (.gen (projectExists D.bound (skip (skip D.payload))))

theorem buildFailures (s : PA D.supply) :
    Proof (.neg D.truth :: D.context) D.fails := by
  have e : Proof D.context (.all (.ex D.trial)) :=
    (((s.more ltSentence).mp (.here _ _)).fresh.fresh.fresh).more _
  apply Proof.gen
  exact Window.addNegative (truth := D.truth.lift)
    (e.more (.neg D.truth)).fresh (.here _ _) (D.forget (Δ := .neg D.truth :: D.context)).fresh

/-- A is to instantiate shape, checked and payload at (b,a,d) in slots
(2,1,0). For payload, the extra slot for z shifts b,a to 3,2. -/
theorem lower (s : PA D.supply) (finite : Proof D.context (.neg D.fails)) :
    PA (.imp ltSentence D.rfn) := by
  apply Proof.intro
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  exact Proof.reductio (D.buildFailures s) (finite.more _)

/-- A prefix accumulates selected tests at one trial. The negative
test is included at every length, even at the empty prefix. -/
structure Diagram where
  item : Form 5
  tests : Form 5
  enough : Form 4
  values : Form 6
  numeralChain : Form 6
  atom : Form 6

def batch (X : Diagram) : Batch 3 :=
  ⟨X.item, .and (.and D.trial (.neg D.hit)) X.tests⟩

def finalAt (X : Diagram) : Form 5 :=
  .and X.enough.lift (D.batch X).cover

def atValue (X : Diagram) (p : Form 6) : Form 3 :=
  .all (.all (.all (.imp (D.finalAt X).lift (.imp X.values p))))

/-- Remaining local sequents. Values is the graph of reading the list
of names in a trial. The code z is not an input to the prefix schedule. -/
structure Rules (X : Diagram) : Prop where
  length : Proof D.counter (.ex X.enough)
  items : Proof D.counter (D.batch X).each
  nil : Proof D.counter (D.batch X).init
  step : Proof D.counter (D.batch X).merge
  readList : Proof D.counter (.all (.all (.imp (D.finalAt X) (.ex X.values))))
  small : Proof D.counter (D.atValue X D.bound)
  numerals : Proof D.counter (D.atValue X X.numeralChain)
  matrix : Proof D.counter (D.atValue X X.atom)
  parse : Proof D.counter (.all (.all (.all
    (.imp X.numeralChain (.imp X.atom (skip (skip D.payload)))))))

theorem finite (X : Diagram) (h : D.Rules X) : Proof D.context (.neg D.fails) := by
  have covered := (D.batch X).allPrefixes h.items h.nil h.step
  let Γ := D.counter
  let Δ := raiseCtx (raiseCtx Γ)
  let fin := D.finalAt X
  have noFinal : Proof Δ (.neg fin) := by
    have miss : Proof (fin :: Δ) (.neg D.hit) := (Proof.here fin Δ).snd.fst.snd
    have vals := (h.readList.fresh.fresh.more fin).mp (.here _ _)
    apply Proof.negI (q := .all (.neg X.values))
    · apply Proof.gen
      apply Proof.negI (q := .and D.bound (skip (skip D.payload)))
      · have read (p : Form 6) (r : Proof Γ (D.atValue X p)) :
            Proof (X.values :: fin.lift :: raiseCtx Δ) p :=
          (((r.fresh.fresh.fresh.more fin.lift).mp (.here _ _)).more X.values).mp (.here _ _)
        have decode := (h.parse.fresh.fresh.fresh.more fin.lift).more X.values
        exact .pair (read _ h.small) ((decode.mp (read _ h.numerals)).mp (read _ h.matrix))
      · have deny : Proof (fin :: Δ) (.all (.neg (.and D.bound (skip (skip D.payload))))) := by
          apply Proof.reductio (q := D.hit)
          · exact .here _ _
          · exact miss.more _
        exact deny.fresh.more _
    · exact vals
  have noLength : Proof Γ (.all (.neg X.enough)) := by
    apply Proof.gen
    apply Proof.negI (q := .all (.neg (D.batch X).cover))
    · apply Proof.gen
      apply Proof.negI (q := fin)
      · exact .pair ((Proof.here X.enough.lift Δ).more _) (.here _ _)
      · exact (noFinal.more X.enough.lift).more _
    · exact covered.fresh.more _
  exact Proof.negI noLength h.length

theorem uniform (X : Diagram) (h : D.Rules X) (s : PA D.supply) :
    PA (.imp ltSentence D.rfn) := D.lower s (D.finite X h)

#check finite
#check uniform
#print axioms forget
#print axioms buildFailures
#print axioms finite
#print axioms uniform
end Triple
end LTF.F.Internal
