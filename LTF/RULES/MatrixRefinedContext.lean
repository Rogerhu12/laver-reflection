import LTF.RULES.OnePointRefinedOriginal
import LTF.RULES.MatrixLocalWidth
import LTF.RULES.MatrixShortAge

/-! The unchanged local context supplies the lower peak required by
the shorter age carrier. Its actual trial, count, source, checked tape,
temporal series, book and full sign table are retained throughout. -/
namespace LTF.RULES.MatrixRefinedContext
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Heredity (Graded)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]

/-- The bound comes from finalAt of this very local trial and the
actual fixed-index source encoding, not from an extra context axiom. -/
theorem peakEight (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    le (num 8) (peak (rho 3)) := by
  apply le_of_not_lt
  intro low
  have seven : le (peak (rho 3)) (num 7) := by
    rw [numeral 7] at low
    exact lt_succ.mp low
  have index : le (S (S (S (add (peak (rho 3)) (peak (rho 3)))))) (num 17) := by
    simpa only [← num_add,← numeral] using
      Wire.succMono (Wire.succMono (Wire.succMono (Wire.plusMono seven seven)))
  have short := lt_of_lt_of_le (Syntax.peakBound (rho 3)) (Syntax.towerMono index)
  rw [MatrixLocalWidth.fixedTower] at short
  exact OnePoint.RefinedOriginal.noSmallLocal p rho ctx short

variable {s t h H l X d q : M} {T : Table s t}

def Ready (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      MatrixInput.WrittenLogic L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d ∧
      MatrixShortAge.Route L (Heredity.Expiry.finite g p) d

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (positive : lt (num 0) h) (large : le (num 8) (peak d))
    (length : le d l) (ready : MatrixInput.Ready C.series d) :
    Ready C.series d := by
  obtain ⟨b,P,raw,rank,p,g,written⟩ := ready
  have first := C.series.front (num 0) (zero_le _)
  have low := lt_of_lt_of_le positive first.start
  have old := Heredity.Expiry.oldPresent g p
    ⟨first.bound (zero_le _),Names.ordDepth _ low low⟩
  exact ⟨b,P,raw,rank,p,g,written,
    MatrixShortAge.route C.series (Heredity.Expiry.finite g p)
      checked large length old⟩

/-- The height and duration bounds concern the original decoded trial.
Only the age carrier of the returned route is lowered to its peak. -/
def PreparedAt (rho : Fin 6 → M) :=
  ∃ q, High.Source (rho 5) (rho 4) q ∧ Checked (rho 3) q ∧
    ∃ eta : Fin 33 → M, ∃ ok : sat eta D.Internal.Supply.slots.checked,
      eta 31 = rho 1 ∧ eta 32 = rho 2 ∧
      ∃ c : Synced (actual eta ok) (S (eta 21)) (eta 27) (S (rho 2)) (eta 29) (eta 20),
        lt (num 1) (S (eta 21)) ∧
        le (add (rho 3) (num 323)) (S (rho 2)) ∧
        lt (add (rho 3) (num 323)) (eta 27) ∧
        le (num 8) (peak (rho 3)) ∧ Ready c.toChain.series (rho 3)

theorem fromLocal {reading : I.Lines.Reading} {rho : Fin 6 → M}
    (ctx : SatCtx rho (H6.Time.localCtx reading.plan)) : PreparedAt rho := by
  obtain ⟨q,source,tape,eta,ok,trial,count,c,base,length,height,ready⟩ :=
    MatrixInput.fromLocal ctx
  have duration : le (rho 3) (S (rho 2)) :=
    le_trans (le_add_right ..) length
  have large := peakEight reading.plan rho ctx
  exact ⟨q,source,tape,eta,ok,trial,count,c,base,length,height,large,
    upgrade c.toChain tape (zero_lt_succ _) large duration ready⟩

theorem fromPieces {rho : Fin 6 → M} (t : M)
    (ctx : SatCtx (ext t rho) H6.Pieces.ctx) : PreparedAt rho := by
  have baseContext : SatCtx rho (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal baseContext

#print axioms peakEight
#print axioms fromLocal
#print axioms fromPieces
end LTF.RULES.MatrixRefinedContext
