import LTF.TOP2.BranchHorizonBook
import LTF.TOP2.BranchHorizonNoLoop

/-!
# The original selected trial with refined equality

The checked proof, source, height, duration, stack and initial
assignment are from one selected data set. There is no search
for another trial or change to the payment.
-/
namespace LTF.TOP3.Command.Age.Matrix.Enriched
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


open Relative (Relation Scale Look spanSize spanLe)
open Relative.Horizon (Seed Ladder)
open Laver.Arith
open LTF.I.References (Checked)
open Heredity (Rows Graded)
open LTF.TOP3.Command.Syntax (limit peak payment count)
variable {raw : M → M → M → Prop} {X q : M}

def Written (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (F : Seed L P)
    (d : M) :=
  ∃ J : Ladder L E F (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧ Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d

theorem filled (C : Chain T h H l X) (p : Env.Finite P b) (E : Rows P raw)
    (F : Seed C.series P) (ok : Checked d q) (f : le (num 9) (peak d))
    (high : lt (add d (num 323)) H) :
    Written C.series p E F d := by
  have width := Matrix.height ok f high
  have lim : lt (spanSize (S (limit d))) H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (zero_lt_succ _)) width
  obtain ⟨J,a⟩ := Relative.Horizon.Tabulate.produce C p E F lim
  obtain ⟨U,e⟩ := book a
  obtain ⟨B,v,g⟩ := Book.write p e width
  exact ⟨J,U,B,v,e,g⟩

open Heredity.Expiry (slots finite restrictedRows restrictedOrigin restrictedSupport
  restrictedDown look oldPresent)

noncomputable abbrev actualSeed (C : Chain T h H l X) {rank : M → M}
    (g : Graded P raw rank s) (p : Env.Finite P b) :=
  Relative.Horizon.profile C (finite g p) (restrictedRows g p) (restrictedOrigin g p)
    (restrictedSupport g p) (fun a b l t h => restrictedDown g p a b l t h) (look g p)

def Equipped (C : Chain T h H l X) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
  ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
    Written C.series (finite g p) (restrictedRows g p) (actualSeed C g p) d ∧
    Route C.series (finite g p) d

theorem equip (C : Chain T h H l X) (ok : Checked d q)
    (pos : lt (num 0) h) (f : le (num 9) (peak d))
    (high : lt (add d (num 323)) H) (length : le d l) :
    Equipped C d := by
  obtain ⟨b,P,raw,rank,p,g⟩ := Heredity.LayerCode.build T pos s
  have start := C.series.front (num 0) (zero_le _)
  have k := lt_of_lt_of_le pos start.start
  refine ⟨b,P,raw,rank,p,g,filled C (Heredity.Expiry.finite g p) (Heredity.Expiry.restrictedRows g p)
    (actualSeed C g p) ok f high,route C.series (Heredity.Expiry.finite g p) ok f length ?_⟩
  exact Heredity.Expiry.oldPresent g p ⟨start.bound (zero_le _),Names.ordDepth _ k k⟩

theorem selected {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧ Equipped c.toChain (σ 5) := by
  obtain ⟨q,src,tape⟩ := selectedSource _ sel
  obtain ⟨η,ok,trial,count,high,c⟩ := original sel
  have cnt : σ 4 = add (add (σ 5) (num 323)) (add (σ 7) (σ 6)) :=
    soundCtx H6.Pieces.count σ sel
  have bound : le (add (σ 5) (num 323)) (σ 4) := by rw [cnt]; exact le_add_right ..
  exact ⟨q,src,tape,η,ok,trial,count,c,baseHigh η ok,
    equip c.toChain tape (zero_lt_succ _) (Syntax.selectedPeak sel)
      (lt_of_le_of_lt bound high) (le_of_lt (lt_succ.mpr (hostLength _ sel)))⟩

#print axioms filled
#print axioms selected
end LTF.TOP3.Command.Age.Matrix.Enriched
