import LTF.A.Reflection
import LTF.F.Payload

namespace LTF.I
open Laver.Arith
open F.Internal

/-- The ambient slots are d,a,b. The extra slot for a valuation precedes
all three, including the proof code d which the partial truth ignores. -/
def triple (B : A.Outer.Backend) (trial : Form 5) (bound : Form 6) : Triple where
  shape := A.Outer.shape (.var 2) (.var 1)
  checked := A.Outer.checked B (.var 2) (.var 1) (.var 0)
  payload := A.Outer.payload (.var 3) (.var 2) (.var 0)
  trial := trial
  bound := bound

variable (B : A.Outer.Backend) (trial : Form 5) (bound : Form 6)

theorem triple_rfn : (triple B trial bound).rfn = A.Outer.RFN B := rfl

theorem payload_slots :
    skip (skip (triple B trial bound).payload) =
      A.Outer.payload (.var 5) (.var 4) (.var 0) := by
  change skip (skip (A.Outer.payload (.var 3) (.var 2) (.var 0) : Form 4)) = _
  rw [skip, skip, A.Outer.payload_sub, A.Outer.payload_sub]
  rfl

/- In order from slot zero the variables here are m,t,z,d,a,b.
Use exactly the body compiled by A, including its two extra binders. -/
private def compiled (p : A.Fm 5) : Form 6 :=
  p.out.sub ((A.Outer.three (.var 3) (.var 2) (.var 0) : A.Outer.Args 3 4).up.up)

def pieces : Payload.Pieces where
  header := compiled (.eq (.var 2) (.pair (.var 1) (.var 0)))
  suffix := compiled (A.dropG (.var 4) (.var 1) (.var 3)).toFm
  matrix := compiled (A.truthBdG (.var 0) (.var 4))

theorem payload_body : (triple B trial bound).payload = pieces.body := rfl

def prefixOK : Form 6 := pieces.suffixes
def matrixOK : Form 6 := pieces.reading

theorem parse {Γ : Context 3} :
    Proof Γ (.all (.all (.all (.imp prefixOK
      (.imp matrixOK (skip (skip (triple B trial bound).payload))))))) := by
  rw [payload_body]
  exact Payload.parse pieces

private def getAt {n : Nat} (z i v : Term n) : Form n :=
  A.Outer.tri (A.getG (.var 0) (.var 1) (.var 2) : A.Bd 3).out.toForm z i v

/-- z,r,i,d,a,b. The head of the trial r is its level s. Only the first
t entries of the complete valuation z must be below that level. -/
def witnessBound : Form 6 :=
  .ex (.ex (.ex (.ex
    (.and (.eq (.var 5) (A.Outer.consT (.var 3) (.var 2)))
      (.and (.eq (.var 9) (A.Outer.consT (.var 1) (.var 0)))
        (.all (.imp (.lt (.var 0) (.var 2))
          (.ex (.and (.lt (.var 0) (.var 5))
            (getAt (.var 6) (.var 1) (.var 0)))))))))))

/- Slot checks, independent of the derivation above. -/
private theorem getAt_spec {n : Nat} (ρ : Env n) (z i v : Term n) :
    (getAt z i v).eval ρ ↔ i.eval ρ < A.Code.length (z.eval ρ) ∧
      A.Code.get (z.eval ρ) (i.eval ρ) = v.eval ρ := by
  rw [getAt, A.Outer.tri, Form.eval_sub, BForm.toForm_correct, A.Bd.eval_out, A.getG_spec]
  rfl

theorem witnessBound_spec (ρ : Env 6) :
    witnessBound.eval ρ ↔ ∃ s rest t m,
      ρ 1 = A.Code.cons s rest ∧ ρ 5 = A.Code.cons t m ∧
      ∀ j, j < t → j < A.Code.length (ρ 0) ∧ A.Code.get (ρ 0) j < s := by
  simp only [witnessBound, Form.eval_ex, Form.eval_and, Form.eval, A.Outer.consT_eval,
    getAt_spec, Term.eval]
  change (∃ s rest t m, ρ 1 = A.Code.cons s rest ∧ ρ 5 = A.Code.cons t m ∧
    ∀ j, j < t → ∃ v, v < s ∧ j < A.Code.length (ρ 0) ∧ A.Code.get (ρ 0) j = v) ↔ _
  constructor
  · rintro ⟨s,rest,t,m,hs,hb,h⟩
    refine ⟨s,rest,t,m,hs,hb,fun j hj => ?_⟩
    obtain ⟨v,hv,hj',he⟩ := h j hj
    exact ⟨hj',he.symm ▸ hv⟩
  · rintro ⟨s,rest,t,m,hs,hb,h⟩
    exact ⟨s,rest,t,m,hs,hb, fun j hj => ⟨_,(h j hj).2,(h j hj).1,rfl⟩⟩

theorem prefixOK_spec (ρ : Env 6) :
    prefixOK.eval ρ ↔ ∀ t m, ρ 5 = A.Code.cons t m →
      t ≤ A.Code.length (ρ 0) ∧ A.Code.drop (ρ 0) t = ρ 4 := by
  simp only [prefixOK, Payload.Pieces.suffixes, Payload.widen, Form.eval, pieces, compiled,
    Form.eval_sub, A.Fm.eval_out, A.Bd.eval_toFm, A.dropG_spec, A.Fm.eval, A.Tm.eval_pair]
  rfl

theorem matrixOK_spec (ρ : Env 6) :
    matrixOK.eval ρ ↔ ∃ t m, ρ 5 = A.Code.cons t m ∧ A.BEval.TrueAt m (ρ 0) := by
  simp only [matrixOK, Payload.Pieces.reading, Payload.widen, Form.eval_ex, Form.eval_and,
    pieces, compiled, Form.eval_sub, A.Fm.eval_out, A.truthBdG_trueAt, A.Fm.eval,
    A.Tm.eval_pair]
  rfl

end LTF.I
