import LTF.DESCENT.Peak
import LTF.DESCENT.Motion
import LTF.DESCENT.Shift
import LTF.DESCENT.Bridge

/-! The raw inputs to the original four PA obligations. There is one
action at the greatest checked index if the host uses E. It recovers
all previous critical graphs by arithmetic induction. With no such
index the proof uses no assumption on ranks or embeddings. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}


theorem Slices.instances (a : Slices A L U) {d : M}
    (source : ∀ m, Peak d m → Nonempty (a.arithmetic.Motion m)) : L.Instances d := by
  rcases lastIndex d with none | ⟨m,h⟩
  · intro n c i p row pass
    exact (none n ⟨c,i,p,row,pass⟩).elim
  obtain ⟨step⟩ := source m h
  have put : TOP3.Critical.Adjoin L.mem := by
    rw [a.lower]
    exact D.insertOne
  intro n c i p row pass
  exact step.valid put (h.2 n ⟨c,i,p,row,pass⟩) (extraProgram pass)

structure Readings (M V T : Type) [Ops M] [IsPA M] (B : G.Arena V T) where
  same : ∀ n, ∀ P : B.Tag n → Prop, G.Pure (B.rel n) id P → B.Named n P
  low : World M (B.level (B.languageOf same) 0).World
  high : World M (B.level (B.languageOf same) 1).World
  lo : low.mem = (B.level (B.languageOf same) 0).mem
  hi : high.mem = (B.level (B.languageOf same) 1).mem
  labels : LabelMap low high (B.adjacent (B.languageOf same) 0).inc
  names : RecordNames B (B.adjacent (B.languageOf same) 0) high

namespace Readings
variable {V T : Type} {B : G.Arena V T} (a : Readings M V T B)

theorem slices : Slices (B.adjacent (B.languageOf a.same) 0) a.low a.high :=
  reflected _ a.lo a.hi a.labels a.names

def Required (d : M) :=
  ∀ m, Peak d m → Nonempty (a.slices.arithmetic.Motion m)

theorem realize {τ : Fin 5 → M} (motion : a.Required (τ 2)) (read : Answers a.low τ) :
    Realization τ :=
  ⟨_,_,_,_,_,_,_,_,_,_,a.slices,a.slices.instances motion,read⟩

theorem pure {d c : M} (free : ∀ m, ¬ Uses d m) (pass : I.References.Checked d c) :
    a.low.Valid c :=
  a.slices.sound (a.slices.instances (fun _ h => (free _ h.1).elim)) pass

end Readings

def HasRecords (τ : Fin 5 → M) :=
  ∃ (V T : Type) (B : G.Arena V T) (a : Readings M V T B),
    a.Required (τ 2) ∧ Answers a.low τ

def RecordSupply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q : N),
    Need ρ z q → HasRecords (tail ρ)

theorem toSupply (source : RecordSupply) : Supply := by
  intro N _ _ ρ z q h
  obtain ⟨_,_,_,a,motion,read⟩ := source N ρ z q h
  exact a.realize motion read

theorem recordLine (source : RecordSupply) : Pieces.Origin (I.Instruction.zf (.var 0)) :=
  line (toSupply source)

end LTF.DESCENT
