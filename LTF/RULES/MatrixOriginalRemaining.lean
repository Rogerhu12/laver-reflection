import LTF.RULES.MatrixOriginalAlternative
import LTF.RULES.MatrixWithoutPair

/-! Remove the actual empty-set and pairing failures from the original contextual
alternative. The same source, checked tape, rejected arithmetic
reading, trial, Book, Lines and endpoint remain in the conclusion. -/
namespace LTF.RULES.MatrixOriginalRemaining
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Relative (Scale Look)
open Heredity (Rows Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X b d q block env : M} {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop}

def Written (L : Series T h H l) (p : Env.Finite P b)
    (E : Rows P raw) (A : Look P raw) (d q : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧
    Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
    MatrixShortAge.Route L p d ∧
    (MatrixWithoutPair.StillOpen L p d B v ∨
      MatrixShortPositive.PositiveOutput L p d B v q)

def Ready (L : Series T h H l) (d q : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      Written L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d q

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (positive : lt (num 0) h) (high : lt (add d (num 323)) H)
    (large : le (num 8) (peak d))
    (ready : MatrixOriginalAlternative.Ready C.series d q) : Ready C.series d q := by
  obtain ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,run,alternative⟩ := ready
  have hi := MatrixInput.height checked high
  have two : le (num 2) (peak d) :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) large
  have three : le (num 3) (peak d) :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 8))) large
  refine ⟨b,P,raw,rank,p,g,J,U,B,v,book,lines,run,?_⟩
  rcases alternative with origin | output
  · exact .inl (MatrixWithoutPair.removePair book lines hi three
      (MatrixWithoutEmpty.removeEmpty book lines hi two positive origin))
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

theorem fromLocal {rho : Fin 6 → M}
    (loc : SatCtx rho (H6.Time.localCtx H6.r.plan)) : PreparedAt rho := by
  obtain ⟨q,source,tape,rejected,eta,ok,trial,count,c,base,length,height,large,ready⟩ :=
    MatrixOriginalAlternative.fromLocal loc
  exact ⟨q,source,tape,rejected,eta,ok,trial,count,c,base,length,height,large,
    upgrade c.toChain tape (lt_trans zero_lt_one base) height large ready⟩

theorem fromPieces {rho : Fin 6 → M} (t : M)
    (ctx : SatCtx (ext t rho) H6.Pieces.ctx) : PreparedAt rho := by
  have loc : SatCtx rho (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal loc

#print axioms upgrade
#print axioms fromLocal
#print axioms fromPieces
end LTF.RULES.MatrixOriginalRemaining
