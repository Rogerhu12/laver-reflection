import LTF.H6.TableWidth
import LTF.H6.TransferTest

/-!
# The original source-table test at width one

Only the source name is fixed. The graph, target, language, and both
table names are arbitrary. The assertion is about this concrete choice
of names, independent of the set-language specification.
-/
namespace LTF.H6.Atomic
open Laver.Arith LTF.A.Model
open LTF.H6.Names (boundary)
open LTF.H6.Run (height AllIn)
open LTF.L1
open LTF.L1.Rows (atUn)
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M] [IsPA M] {j : M}

theorem noSource (ρ : Fin 18 → M) (ok : AllIn 10 ρ)
    (n : ρ 3 = History.beta (num 1)) (src : ρ 6 = boundary j) :
    ¬ sat ρ (Top.sourceTable a) := by
  let θ := objects (by decide : 0 < 10) ok
  have e : θ 6 = Omega.numeral (height 10 ρ) (num 1) := Subtype.ext n
  intro yes
  apply noTarski (θ := θ) (m := 10) (j := j) 6 3 7 8 e src
  exact (Semantics.part stage (B.EmbeddingFormula.tarski 6 3 7 8 (m := 10))
    ρ θ rfl (fun _ => rfl)).mp yes

theorem noTransfer (σ : Fin 14 → M) (d : sat σ (Top.domain a))
    (src : σ 2 = boundary j) : ¬ sat σ (Top.transfer a) := by
  intro t
  have ok := labels σ d
  have chosen := t (History.beta (num 1)) (width _ σ ok)
  simp only [hide,sat_ex] at chosen
  obtain ⟨f,s,b,u⟩ := chosen
  simp only [Top.tables,sat_and] at u
  have typed := u.1
  simp only [Top.typedTables,a,sat_and,atUn 10,Adjacent.high] at typed
  have a7 := extend ok (Names.finite_dom (num 1) (height 6 σ))
  have a8 := extend a7 (x := f) typed.1
  have a9 := extend a8 (x := s) typed.2.1
  have a10 := extend a9 (x := b) typed.2.2
  exact noSource (j := j) _ a10 rfl src u.2.2.1

def sourceIs (i : Term 14) : Form 14 :=
  .eq (.var 2) (Names.Code.boundT i)

theorem noTransferPA (i : Term 14) :
    Proof [] (.imp (Top.domain a) (.imp (sourceIs i) (.neg (Top.transfer a)))) := by
  apply I.consequence
  intro N _ _ σ _ d src
  exact noTransfer (j := val σ i) σ d src

#print axioms noSource
#print axioms noTransferPA
end LTF.H6.Atomic
