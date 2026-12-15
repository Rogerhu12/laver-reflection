import LTF.RULES.MatrixLocalInput
import LTF.RULES.MatrixInitialEquality

/-! All logical origins at one actual initial point recovered from
the original local trial.  The book, zero assignment and columns
are constructed without a schemeAt or a peak hypothesis.  This
does not provide a later replay interval or a cost-free Reader. -/
namespace LTF.RULES.MatrixLocalLogic
open Laver.Arith LTF.A.Model LTF.LA2.Checker
open LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Relative (Scale spanSize)
open Heredity (Rows Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X b d q : M} {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop}

def Written (L : Series T h H l) (p : Env.Finite P b)
    (E : Rows P raw) (A : Relative.Look P raw) (d : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧
    Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
    ∃ w : Matrix.state L p d,
      w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
      (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
      (∀ k, le k H → w.1.col k = L.col (num 0) k) ∧
      ∀ i u c, lt i (num 7) → Wire.Occurs d c (pair i u) →
        Checked (singleton c (pair i u)) c → ¬ Negative B v c w

def Ready (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      Written L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (positive : lt (num 0) h) (high : lt (add d (num 323)) H)
    (ready : MatrixInput.Ready C.series d) : Ready C.series d := by
  obtain ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,_⟩ := ready
  have start := C.series.front (num 0) (zero_le _)
  have low := lt_of_lt_of_le positive start.start
  have old := Heredity.Expiry.oldPresent g p
    ⟨start.bound (zero_le _),Names.ordDepth _ low low⟩
  exact ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,
    MatrixInitialEquality.initialLogical book lines (MatrixInput.height checked high) checked old⟩

/-- Slots remain z, original trial, original count, d, a, b. -/
def PreparedAt (ρ : Fin 6 → M) :=
  ∃ q, High.Source (ρ 5) (ρ 4) q ∧ Checked (ρ 3) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = ρ 1 ∧ η 32 = ρ 2 ∧
      ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (ρ 2)) (η 29) (η 20),
        lt (num 1) (S (η 21)) ∧
        le (add (ρ 3) (num 323)) (S (ρ 2)) ∧
        lt (add (ρ 3) (num 323)) (η 27) ∧ Ready c.toChain.series (ρ 3)

theorem fromLocal {reading : I.Lines.Reading} {ρ : Fin 6 → M}
    (ctx : SatCtx ρ (H6.Time.localCtx reading.plan)) : PreparedAt ρ := by
  obtain ⟨q,source,tape,η,ok,trial,count,c,base,length,height,ready⟩ :=
    MatrixInput.fromLocal ctx
  exact ⟨q,source,tape,η,ok,trial,count,c,base,length,height,
    upgrade c.toChain tape (zero_lt_succ _) height ready⟩

theorem fromPieces {ρ : Fin 6 → M} (t : M)
    (ctx : SatCtx (ext t ρ) H6.Pieces.ctx) : PreparedAt ρ := by
  have context : SatCtx ρ (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal context

#print axioms upgrade
#print axioms fromLocal
#print axioms fromPieces
end LTF.RULES.MatrixLocalLogic
