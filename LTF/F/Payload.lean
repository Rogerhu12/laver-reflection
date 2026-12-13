import LTF.F.Numerals

/-! Build an existential payload by combining the matrix and the parameter
tail under the very same two binders. The order from inside out is
(matrix code, existential count, full assignment, ...). -/
namespace LTF.F.Internal.Payload
open Laver.Arith

variable {n : Nat} {Γ : Context n}

theorem mapEx {a b : Form (n+1)} (step : Proof Γ (.all (.imp a b))) :
    Proof Γ (.imp (.ex a) (.ex b)) := by
  apply Proof.intro
  apply Proof.negI (q := .all (.neg a))
  · apply Proof.gen
    apply Proof.negI (q := b)
    · exact (((step.more (.ex a)).more (.all (.neg b))).fresh.more a).mp (.here _ _)
    · exact (Proof.here (.all (.neg b)) (.ex a :: Γ)).fresh.more a
  · exact (Proof.here (.ex a) Γ).more _

theorem assemble (header suffix matrix : Form (n+2)) :
    Proof Γ (.imp (.all (.all (.imp header suffix)))
      (.imp (.ex (.ex (.and header matrix)))
        (.ex (.ex (.and header (.and suffix matrix)))))) := by
  apply Proof.intro
  refine mapEx (.gen (mapEx (.gen ?_)))
  let h := Form.all (.all (.imp header suffix))
  let Δ := raiseCtx (raiseCtx (h :: Γ))
  apply Proof.intro
  have e := Proof.here (.and header matrix) Δ
  have s : Proof Δ (.imp header suffix) := (Proof.here h Γ).fresh.fresh
  exact .pair e.fst (.pair ((s.more _).mp e.fst) e.snd)

/-- A quantified truth payload before the two existential binders
are prefixed, in context (c,k,z,d,a,b). -/
structure Pieces where
  header : Form 6
  suffix : Form 6
  matrix : Form 6

def widen (f : Form 6) : Form 8 :=
  (f.sub (Sub.shift 3).up.up.up).sub (Sub.shift 4).up.up.up

def Pieces.body (P : Pieces) : Form 4 :=
  .ex (.ex (.and P.header (.and P.suffix P.matrix)))

def Pieces.suffixes (P : Pieces) : Form 6 :=
  .all (.all (.imp (widen P.header) (widen P.suffix)))

def Pieces.reading (P : Pieces) : Form 6 :=
  .ex (.ex (.and (widen P.header) (widen P.matrix)))

theorem parse (P : Pieces) {Δ : Context 3} :
    Proof Δ (.all (.all (.all
      (.imp P.suffixes (.imp P.reading (skip (skip P.body))))))) :=
  .gen (.gen (.gen (assemble (widen P.header) (widen P.suffix) (widen P.matrix))))

/-- Adapter for a decomposed A payload. -/
theorem parsed (D : Triple) (X : Triple.Diagram) (P : Pieces)
    (body : D.payload = P.body) (params : X.numeralChain = P.suffixes)
    (atom : X.atom = P.reading) :
    Proof D.counter (.all (.all (.all
      (.imp X.numeralChain (.imp X.atom (skip (skip D.payload))))))) := by
  rw [body, params, atom]
  exact parse P

/-- Use the numeral trace, with the guard for each active chain, to
derive the suffix test. The last premise only concerns decoding the
recorded final values as the tail of z. -/
theorem suffixesOfTrace (D : Triple) (X : Triple.Diagram) (P : Pieces)
    (C : Trace.Chain 7)
    (z : Proof (Trace.valueCtx D X) (.all C.base))
    (down : Proof (Trace.valueCtx D X) (.all C.down))
    (step : Proof (Trace.valueCtx D X) (.all C.succ))
    (readTail : Proof (Trace.valueCtx D X) (.imp (.all (.all C.correct)) P.suffixes)) :
    Proof D.counter (D.atValue X P.suffixes) := by
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  apply Proof.intro
  exact readTail.mp (.gen (C.inductionPA z.fresh down.fresh step.fresh))

#check parsed
#check suffixesOfTrace
#print axioms parse
#print axioms suffixesOfTrace
end LTF.F.Internal.Payload
