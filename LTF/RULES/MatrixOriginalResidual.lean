import LTF.RULES.MatrixOriginalDispute
import LTF.RULES.MatrixShortNonlogical
import LTF.TOP3.MatrixOrdinary

/-! The original Pieces context supplies the original host, source
and failed ordinary arithmetic reading.  Its decoded trial supplies
the same short-carrier table.  Logical failures are removed from that
table without changing the ZF or embedding programs that remain. -/
namespace LTF.RULES.MatrixOriginalResidual
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Relative (Scale Look)
open Heredity (Rows Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X b d q : M} {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop}

theorem originalHost {rho : Fin 6 → M}
    (loc : SatCtx rho (H6.Time.localCtx H6.r.plan)) :
    High.Host (High.args (rho 5) (rho 4) (rho 3)) := by
  have coordinates : rho =
      ext (rho 0) (ext (rho 1) (ext (rho 2) (High.args (rho 5) (rho 4) (rho 3)))) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  apply (High.host_iff _).mpr
  refine ⟨rho 2,rho 1,rho 0,?_⟩
  rw [← coordinates]
  exact loc

def Written (L : Series T h H l) (p : Env.Finite P b)
    (E : Rows P raw) (A : Look P raw) (d q : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧
    Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
    MatrixShortAge.Route L p d ∧
    (MatrixShortNonlogical.StillOpen L p d B v ∨
      MatrixShortDispute.LostOutput L p d B v q)

def Ready (L : Series T h H l) (d q : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      Written L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d q

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (high : lt (add d (num 323)) H) (large : le (num 8) (peak d))
    (ready : MatrixOriginalDispute.Ready C.series d q) : Ready C.series d q := by
  obtain ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,run,alternative⟩ := ready
  refine ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,run,?_⟩
  have two : le (num 2) (peak d) :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) large
  rcases alternative with origin|output
  · exact .inl (MatrixShortNonlogical.lostNonlogical C book lines
      (MatrixInput.height checked high) two origin)
  exact .inr output

def PreparedAt (rho : Fin 6 → M) :=
  ∃ q, High.Source (rho 5) (rho 4) q ∧ Checked (rho 3) q ∧ Rejected q ∧
    ∃ eta : Fin 33 → M, ∃ ok : sat eta D.Internal.Supply.slots.checked,
      eta 31 = rho 1 ∧ eta 32 = rho 2 ∧
      ∃ c : Synced (actual eta ok) (S (eta 21)) (eta 27) (S (rho 2)) (eta 29) (eta 20),
        lt (num 1) (S (eta 21)) ∧
        le (add (rho 3) (num 323)) (S (rho 2)) ∧
        lt (add (rho 3) (num 323)) (eta 27) ∧
        le (num 8) (peak (rho 3)) ∧ Ready c.toChain.series (rho 3) q

/-- This use of the host is specific to the original reading r. -/
theorem fromLocal {rho : Fin 6 → M}
    (loc : SatCtx rho (H6.Time.localCtx H6.r.plan)) : PreparedAt rho := by
  obtain ⟨q,source,tape,eta,ok,trial,count,c,base,length,height,large,ready⟩ :=
    MatrixOriginalDispute.fromLocal (reading := H6.r) loc
  exact ⟨q,source,tape,Matrix.fromSource (originalHost loc) source,
    eta,ok,trial,count,c,base,length,height,large,
    upgrade c.toChain tape height large ready⟩

theorem fromPieces {rho : Fin 6 → M} (t : M)
    (ctx : SatCtx (ext t rho) H6.Pieces.ctx) : PreparedAt rho := by
  have loc : SatCtx rho (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal loc

#print axioms originalHost
#print axioms upgrade
#print axioms fromLocal
#print axioms fromPieces
end LTF.RULES.MatrixOriginalResidual
