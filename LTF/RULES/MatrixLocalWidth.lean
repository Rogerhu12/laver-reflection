import LTF.RULES.OnePointTrial
import LTF.RULES.MatrixReplacementTime
import LTF.RULES.MatrixLocalInput

/-! A consumer on the external Matrix dependency tree. The original
Time finalAt eliminates the small-peak obstruction to the width route.
This is a paid logical-line interval, not a replacement of H6's reader
and not a full replay bound. -/
namespace LTF.RULES.MatrixLocalWidth
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.LA2.Checker LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look spanSize)
open Heredity (Rows Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]

theorem fixedTower (n : Nat) :
    Syntax.tower (num n : M) = OnePoint.Bounds.tower n := by
  induction n with
  | zero => exact Syntax.start
  | succ n ih =>
    rw [numeral n,Syntax.rise,ih]
    rfl

/-- The missing lower-peak fact uses finalAt of this very trial.
Source and Checked alone do not imply it. -/
theorem peakSix (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    le (num 6) (peak (rho 3)) := by
  apply le_of_not_lt
  intro low
  have five : le (peak (rho 3)) (num 5) := by
    rw [numeral 5] at low
    exact lt_succ.mp low
  have index : le (S (S (S (add (peak (rho 3)) (peak (rho 3)))))) (num 13) := by
    simpa only [← num_add,← numeral] using
      Wire.succMono (Wire.succMono (Wire.succMono (Wire.plusMono five five)))
  have short := lt_of_lt_of_le (Syntax.peakBound (rho 3)) (Syntax.towerMono index)
  rw [fixedTower] at short
  exact OnePoint.Original.noSmallLocal p rho ctx short

variable {s t h H l X b d q : M} {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop}

def Written (L : Series T h H l) (p : Env.Finite P b)
    (E : Rows P raw) (A : Look P raw) (d : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧
    Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
    MatrixReplacementTime.Route L p d ∧
    ∀ i u c, lt i (num 7) → Wire.Occurs d c (pair i u) →
      Checked (singleton c (pair i u)) c →
      RateCost L p (limit d) (S (peak d)) d B v (MatrixReplacementTime.rate d) c

def Ready (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      Written L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (positive : lt (num 0) h) (high : lt (add d (num 323)) H)
    (length : le d l) (large : le (num 6) (peak d))
    (ready : MatrixInput.Ready C.series d) : Ready C.series d := by
  obtain ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,_⟩ := ready
  have first := C.series.front (num 0) (zero_le _)
  have low := lt_of_lt_of_le positive first.start
  have old := Heredity.Expiry.oldPresent g p
    ⟨first.bound (zero_le _),Names.ordDepth _ low low⟩
  refine ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,?_,?_⟩
  · exact MatrixReplacementTime.route C.series (Heredity.Expiry.finite g p)
      checked large length old
  · exact fun i u c small hit ok =>
      MatrixReplacementTime.logicalPaid (C := C) book lines
        (MatrixInput.height checked high) small hit ok

/-- All original data, including the trial and count, remain visible. -/
def PreparedAt (rho : Fin 6 → M) :=
  ∃ q, High.Source (rho 5) (rho 4) q ∧ Checked (rho 3) q ∧
    ∃ eta : Fin 33 → M, ∃ ok : sat eta D.Internal.Supply.slots.checked,
      eta 31 = rho 1 ∧ eta 32 = rho 2 ∧
      ∃ c : Synced (actual eta ok) (S (eta 21)) (eta 27) (S (rho 2)) (eta 29) (eta 20),
        lt (num 1) (S (eta 21)) ∧
        le (add (rho 3) (num 323)) (S (rho 2)) ∧
        lt (add (rho 3) (num 323)) (eta 27) ∧ Ready c.toChain.series (rho 3)

theorem fromLocal {reading : I.Lines.Reading} {rho : Fin 6 → M}
    (ctx : SatCtx rho (H6.Time.localCtx reading.plan)) : PreparedAt rho := by
  obtain ⟨q,source,tape,eta,ok,trial,count,c,base,length,height,ready⟩ :=
    MatrixInput.fromLocal ctx
  have duration : le (rho 3) (S (rho 2)) :=
    le_trans (le_add_right ..) length
  exact ⟨q,source,tape,eta,ok,trial,count,c,base,length,height,
    upgrade c.toChain tape (zero_lt_succ _) height duration
      (peakSix reading.plan rho ctx) ready⟩

theorem fromPieces {rho : Fin 6 → M} (t : M)
    (ctx : SatCtx (ext t rho) H6.Pieces.ctx) : PreparedAt rho := by
  have baseContext : SatCtx rho (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal baseContext

#print axioms peakSix
#print axioms fromLocal
end LTF.RULES.MatrixLocalWidth
