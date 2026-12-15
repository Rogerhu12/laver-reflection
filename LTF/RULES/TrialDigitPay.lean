import LTF.RULES.TrialDigitDef
import LTF.RULES.TrialDigitInstall

/-! The numeric extension needs three steps per task even if a
challenged value or the number of its parameters is nonstandard.
Each choice retains the arbitrary incoming test and the full tail. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (Ok beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
open LTF.TOPJOIN (Site fieldFrame)
variable {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {tall : lt (S (num 0)) H}
open LTF.TOPJOIN (AuxSlot Keeps AnySlot AuxStart)
variable {B : Test (fieldFrame L (finite g p) d)}

noncomputable def ledger (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h)
    (hr : lt (S (num 0)) H) (i : M) : Test (fieldFrame L (finite g p) d) where
  holds w := ∀ j, lt j i → Known pos w j
  stable := fun e t j l => (MapAt.step hr pos i e).known (le_of_lt l) (t j l)
  cov := fun e t j l => (MapAt.move hr pos i e).known (le_of_lt l) (t j l)

theorem writeBoth (R : Request M) (hr : lt (S (num 0)) H)
    (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → Keeps B x)
    (path : Pinned.Step (add (num 2) n) w o)
    (b : B w) (ok : ∀ j, le j i → Known pos w j) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Paid R pos i y := by
  obtain ⟨a,early,tail⟩ := Pinned.Step.split path
  obtain ⟨v,vfit,vsel⟩ := At.available w i
  obtain ⟨t,tfit,tsel⟩ := R.available w i
  have next : AuxSlot i (nextSlot i) := .inr (.inl rfl)
  have wit : AuxSlot i (witness i) := .inl rfl
  obtain ⟨a₁,z₁,path₁,change₁,atV⟩ :=
    put tail (auxRoom width low next) (fitAfter vfit early)
  have small : Ok s (a₁.point.col (num 0)) (beta t) := by
    rw [← change₁.2.2.1]
    exact fitAfter tfit early
  obtain ⟨a₂,z₂,path₂,change₂,atT⟩ := put path₁ (auxRoom width low wit) small
  have via := ((MapAt.step hr pos i early).trans
    (MapAt.edit pos (auxWide next) change₁)).trans (MapAt.edit pos (auxWide wit) change₂)
  have bn := free _ next change₁ (B.stable early b)
  refine ⟨a₂,z₂,path₂,free _ wit change₂ bn,ready R hr ok via ?_ ?_⟩
  · intro m h
    rw [← vsel m h]
    exact At.keeps _ (tagNe (a := 12) (b := 11) (by decide) _ _) change₂ atV
  intro m h
  rw [← tsel m h]
  exact atT

theorem advance (R : Request M) (hr : lt (S (num 0)) H)
    (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → Keeps B x)
    (path : Pinned.Step (add (num 3) n) w o)
    (b : B w) (old : ∀ j, lt j i → Paid R pos j w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Paid R pos i y := by
  let A := ledger L g p d pos hr i
  have prior : A w := fun j l => (old j l).1 _ (le_refl _)
  rw [numeral 2,succ_add] at path
  obtain ⟨a,z,h,⟨keep,past⟩,now⟩ :=
    decideAt hr (B := B.both A) pos i path ⟨b,prior⟩
  apply writeBoth R hr width low free h keep
  intro j l
  rcases l with lt|rfl
  · exact past j lt
  exact now

theorem startNumbers (base : lt (num 1) h) (positive : lt (num 0) k)
    (width : le (pair (num 20) k) d) (free : ∀ x, AuxStart x → Keeps B x)
    (path : Pinned.Step n w o) (b : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Initial y := by
  have first : AuxStart (block : M) := .inl rfl
  have zero : AuxStart (origin : M) := .inr (.inl rfl)
  have available : Ok s (w.point.col (num 0)) (omega M) :=
    ⟨w.point.front.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le base w.point.front.start)⟩
  obtain ⟨a,z,t,h,gate⟩ := put path (startRoom width positive first) available
  have small : Ok s (a.point.col (num 0)) (beta (num 0)) :=
    ⟨a.point.front.bound (zero_le _),
      Names.betaDepth (lt_of_lt_of_le (lt_trans zero_lt_one base) a.point.front.start)⟩
  obtain ⟨a',z',t',h',digit⟩ := put t (startRoom width positive zero) small
  refine ⟨a',z',t',free _ zero h' (free _ first h b),?_,digit⟩
  rw [← h'.2.2.1]
  exact Alias.change gate h'.2.2.2 (tagNe (a := 13) (b := 14) (by decide) _ _)

#print axioms advance
#print axioms startNumbers
end LTF.RULES.LongTrial.Number
