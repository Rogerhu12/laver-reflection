import LTF.F.Payload

/-! Local PA rules for realization of the empty prefix and individual
witness bounds. -/
namespace LTF.F.Internal
open Laver.Arith

namespace Triple
variable (D : Triple) (X : Diagram)

/-- The trial from the failure hypothesis suffices at prefix zero.
No extra edge is requested by the empty list. -/
theorem start (trivialTests :
    Proof D.counter (.all (X.tests.sub (Sub.plug (.num 0 : Term 3)).up))) :
    Proof D.counter (D.batch X).init := by
  let s := (Sub.plug (.num 0 : Term 3)).up
  let failure := Form.and D.trial (.neg D.hit)
  have hf : Proof D.counter (.ex (failure.sub s)) :=
    (Proof.here D.fails D.context).spec (.num 0)
  have introTest : Proof D.counter
      (.all (.imp (failure.sub s) (.and (failure.sub s) (X.tests.sub s)))) :=
    .gen (.intro (.pair (.here _ _) (trivialTests.fresh.more _)))
  exact (Payload.mapEx introTest).mp hf

namespace Component

variable {n : Nat} {Γ : Context n}

theorem up {p : Form n} (h : Proof Γ p) : Proof (raiseCtx Γ) p.lift :=
  ((show Proof Γ (.imp p (.all p.lift)) from .intro (.gen (.here _ _))).mp h).fresh

theorem bindTwo {a b : Form (n+2)}
    (ex : Proof Γ (.ex (.ex a))) (f : Proof (a :: raiseCtx (raiseCtx Γ)) b) :
    Proof Γ (.ex (.ex b)) :=
  (Payload.mapEx (.gen (Payload.mapEx (.gen (.intro f))))).mp ex

def cons (s t : Term n) : Term n :=
  .mul (.pow (.num 2) s) (.add (.mul (.num 2) t) (.num 1))

def header : Form 5 :=
  .ex (.and (.ex (.eq (.var 2) (cons (.var 1) (.var 0)))) (.lt (.num 0) (.var 0)))

/-- At s,tail read the code of the trial in original slot 1.
At t,m read the formula code in original slot 5. -/
def trialEq : Form 8 := .eq (.var 3) (cons (.var 1) (.var 0))
def blockEq : Form 8 := .eq (.var 7) (cons (.var 1) (.var 0))

theorem trialLevel (h : Proof [] (.imp D.trial header)) :
    Proof (Trace.valueCtx D X) (.ex (.ex trialEq)) := by
  have g : Proof (Trace.valueCtx D X) (D.finalAt X).lift :=
    (Proof.here (D.finalAt X).lift _).more _
  have e : Proof (Trace.valueCtx D X)
      (.ex (.and (.ex trialEq) (.lt (.num 0) (.var 0)))) :=
    (up h).closed.mp g.snd.fst.fst
  have first : Proof (Trace.valueCtx D X)
      (.all (.imp (.and (.ex trialEq) (.lt (.num 0) (.var 0))) (.ex trialEq))) :=
    .gen (.intro (.fst (.here _ _)))
  exact (Payload.mapEx first).mp e

theorem blockHeader {Δ : Context 6} (P : Payload.Pieces)
    (eq : Payload.widen P.header = blockEq) (h : Proof Δ P.reading) :
    Proof Δ (.ex (.ex blockEq)) := by
  rw [← eq]
  exact bindTwo (a := .and (Payload.widen P.header) (Payload.widen P.matrix)) h
    (.fst (.here _ _))

/-- The code constructor in the compiler may expand numeral symbols. -/
theorem convertedHeader {Δ : Context 6} (P : Payload.Pieces)
    (eq : Proof [] (.imp (Payload.widen P.header) blockEq)) (h : Proof Δ P.reading) :
    Proof Δ (.ex (.ex blockEq)) :=
  bindTwo (a := .and (Payload.widen P.header) (Payload.widen P.matrix)) h
    (eq.closed.mp (.fst (.here _ _)))

/-- Both headers are fixed outside the component index. In the innermost
context the slots are v,j,m,t,rest,s,z,r,i,d,a,b. -/
def requested : Form 11 := .lt (.var 0) (.var 2)
def range : Form 12 := .lt (.var 0) (.var 5)
def entries (get : Form 12) : Form 10 :=
  .all (.imp requested (.ex (.and range get)))
def bound (get : Form 12) : Form 6 :=
  .ex (.ex (.ex (.ex
    (.and (.eq (.var 5) (cons (.var 3) (.var 2)))
      (.and (.eq (.var 9) (cons (.var 1) (.var 0))) (entries get))))))

def fixed (Δ : Context 6) : Context 10 :=
  .eq (.var 9) (cons (.var 1) (.var 0)) ::
    raiseCtx (raiseCtx (trialEq :: raiseCtx (raiseCtx Δ)))

theorem boundList {Δ : Context 6} (get : Form 12)
    (trial : Proof Δ (.ex (.ex trialEq))) (body : Proof Δ (.ex (.ex blockEq)))
    (each : Proof (fixed Δ) (entries get)) : Proof Δ (bound get) := by
  let ctx := trialEq :: raiseCtx (raiseCtx Δ)
  let tag : Form 10 := .eq (.var 9) (cons (.var 1) (.var 0))
  let prior : Form 10 := .eq (.var 5) (cons (.var 3) (.var 2))
  have e : Proof ctx (.ex (.ex tag)) := (up (up body)).more trialEq
  have old : Proof (fixed Δ) prior :=
    (up (up (Proof.here trialEq (raiseCtx (raiseCtx Δ))))).more tag
  exact bindTwo (b := .ex (.ex (.and prior (.and tag (entries get))))) trial
    (bindTwo (b := .and prior (.and tag (entries get))) e (.pair old (.pair (.here _ _) each)))

theorem allSmall {Δ : Context 10} (get eligible : Form 12)
    (names : Proof Δ (.all (.imp requested (.ex (.and get eligible)))))
    (initial : Proof Δ (.all (.all (.imp eligible range)))) :
    Proof Δ (entries get) := by
  have point : Proof (raiseCtx Δ) (.all (.imp (.and get eligible) (.and range get))) := by
    apply Proof.gen
    apply Proof.intro
    have h := Proof.here (.and get eligible) (raiseCtx (raiseCtx Δ))
    exact .pair ((initial.fresh.fresh.more _).mp h.snd) h.fst
  exact .gen (names.fresh.chain (Payload.mapEx point))

end Component

/-- The digit formula here is applied to (z,j,v), at 6,1,0.
The local matrix premise is used twice, to recover the block length
and to supply the actual bounded evaluation. -/
structure Remaining (P : Payload.Pieces) (C : Trace.Chain 7) (get eligible : Form 12) : Prop where
  body : D.payload = P.body
  suffix : X.numeralChain = P.suffixes
  atom : X.atom = P.reading
  bound : D.bound = Component.bound get
  code : Proof [] (.imp (Payload.widen P.header) Component.blockEq)
  projection : Proof [] (.imp D.trial Component.header)
  length : Proof D.counter (.ex X.enough)
  items : Proof D.counter (D.batch X).each
  emptyTests : Proof D.counter (.all (X.tests.sub (Sub.plug (.num 0 : Term 3)).up))
  step : Proof D.counter (D.batch X).merge
  list : Proof D.counter (.all (.all (.imp (D.finalAt X) (.ex X.values))))
  names : Proof (Component.fixed (Trace.valueCtx D X))
    (.all (.imp Component.requested (.ex (.and get eligible))))
  initial : Proof (Component.fixed (Trace.valueCtx D X))
    (.all (.all (.imp eligible Component.range)))
  zero : Proof (Trace.valueCtx D X) (.all C.base)
  down : Proof (Trace.valueCtx D X) (.all C.down)
  successor : Proof (Trace.valueCtx D X) (.all C.succ)
  tail : Proof (Trace.valueCtx D X) (.imp (.all (.all C.correct)) P.suffixes)
  matrix : Proof (Trace.valueCtx D X) P.reading

theorem reduce (P : Payload.Pieces) (C : Trace.Chain 7) (get eligible : Form 12)
    (r : D.Remaining X P C get eligible) : D.Rules X where
  length := r.length
  items := r.items
  nil := D.start X r.emptyTests
  step := r.step
  readList := r.list
  small := by
    rw [r.bound]
    have each := Component.allSmall get eligible r.names r.initial
    have out := Component.boundList get (Component.trialLevel D X r.projection)
      (Component.convertedHeader P r.code r.matrix) each
    exact .gen (.gen (.gen (.intro (.intro out))))
  numerals := by
    rw [r.suffix]
    exact Payload.suffixesOfTrace D X P C r.zero r.down r.successor r.tail
  matrix := by
    rw [r.atom]
    exact .gen (.gen (.gen (.intro (.intro r.matrix))))
  parse := Payload.parsed D X P r.body r.suffix r.atom

#check reduce
#print axioms start
#print axioms Component.boundList
#print axioms Component.allSmall
#print axioms reduce
end Triple
end LTF.F.Internal
