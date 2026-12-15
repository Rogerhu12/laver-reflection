import LTF.DESCENT.Tests
import LTF.DESCENT.Quotient
import LTF.G.RawSyntax

/-! A single family of selected tests in the upper cut suffices. The
same record is used with its original parameter when cutting a lower
set. It need not be moved to the smaller domain. -/
namespace LTF.DESCENT
open LTF.A.Model
open LTF.LA2.Checker (WF)
variable {M V S : Type} [Ops M] [IsPA M] {B : G.Arena V S} {n : Nat}
  {D : G.Level (B.rel n)} {F : G.Level (B.rel (n+1))}
  {L : World M D.World} {U : World M F.World}

def NamedReading (B : G.Arena V S) {k : Nat} (F : G.Level (B.rel k))
    (U : World M F.World) :=
  ∀ p e i, WF p → B.Named k (F.Pull (U.atSlot p e i))

theorem NamedReading.name (h : NamedReading B F U)
    {P : F.World → Prop} (hp : U.Represented P) :
    B.Named (n+1) (F.Pull P) := by
  obtain ⟨p,e,i,w,eq⟩ := hp
  have a : U.atSlot p e i = P := funext fun x => propext (eq x)
  rw [← a]
  exact h _ _ _ w

theorem restrictName (A : G.Adj D F (B.up n))
    {P : F.World → Prop} (h : B.Named (n+1) (F.Pull P)) :
    B.Named n (D.Pull (fun x => P (A.inc x))) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun x => (ht (B.up n x)).trans ?_⟩
  constructor
  · rintro ⟨w,v⟩
    exact ⟨(A.good x).mpr w,v⟩
  · rintro ⟨w,v⟩
    exact ⟨(A.good x).mp w,v⟩

theorem fromRecords (A : G.Adj D F (B.up n)) (lo : L.mem = D.mem)
    (hi : U.mem = F.mem) (transfer : Elementary L U A.inc)
    (records : NamedReading B F U) : Slices A L U := by
  refine ⟨lo,hi,transfer,?_,?_⟩
  · intro z
    have test := records.name (U.memberTest z)
    rw [hi] at test
    exact B.slice (restrictName A test)
  · intro P wanted
    exact B.slice (records.name (U.represent wanted))

theorem atZero (B : G.Arena V S)
    (same : ∀ k, ∀ P : B.Tag k → Prop, G.Pure (B.rel k) id P → B.Named k P)
    (L : World M (B.level (B.languageOf same) 0).World)
    (U : World M (B.level (B.languageOf same) 1).World)
    (lo : L.mem = (B.level (B.languageOf same) 0).mem)
    (hi : U.mem = (B.level (B.languageOf same) 1).mem)
    (transfer : Elementary L U (B.adjacent (B.languageOf same) 0).inc)
    (records : NamedReading B (B.level (B.languageOf same) 1) U) :
    Slices (B.adjacent (B.languageOf same) 0) L U :=
  fromRecords (B.adjacent (B.languageOf same) 0) lo hi transfer records

end LTF.DESCENT
