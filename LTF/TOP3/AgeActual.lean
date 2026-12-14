import LTF.TOP3.AgeSupply
import LTF.TOP3.LookExpiry
import LTF.TOP3.ExpiryBuild

/-! Instantiate the first auxiliary guard with the actual family of
names and the series extracted from the selected host. This lemma
constructs observations and time for the binary predicates. -/
namespace LTF.TOP3.Command.Age
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity
open Relative (Scale)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d : M}
  {T : Table s t} {L : Series T h H l}

def Starts (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
  ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
    ∀ n, paid n d →
    ∃ J : Scale L (Expiry.restrictedRows g p) (Expiry.look g p) (S (load n)),
      Start L (Expiry.restrictedRows g p) (Expiry.look g p) n J

theorem actualStart {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      Starts c.toChain.series (σ 5) := by
  obtain ⟨η,ok,trial,count,c,pick⟩ := atSelected sel
  obtain ⟨b,P,raw,rank,p,g⟩ := Heredity.LayerCode.build (actual η ok) (zero_lt_succ (η 21)) (η 26)
  exact ⟨η,ok,trial,count,c,b,P,raw,rank,p,g,
    pick (Expiry.finite g p) (Expiry.restrictedRows g p) (Expiry.look g p)⟩

theorem alwaysFour (start : Starts L d) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
    ∃ J : Scale L (Expiry.restrictedRows g p) (Expiry.look g p) (S (load (num 4))),
      Start L (Expiry.restrictedRows g p) (Expiry.look g p) (num 4) J := by
  obtain ⟨b,P,raw,rank,p,g,a⟩ := start
  exact ⟨b,P,raw,rank,p,g,a _ (four d)⟩

#print axioms actualStart
#print axioms alwaysFour
end LTF.TOP3.Command.Age
