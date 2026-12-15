import LTF.DESCENT.Records
import LTF.DESCENT.Tarski

/-! Recover the elementary inclusion from the actual shift on raw
tests. Only tests with old parameters need a preimage under the shift.
This does not require a preimage of an arbitrary upper label. -/
namespace LTF.DESCENT
open LTF.A.Model
open LTF.LA2.Checker (WF)
variable {M V S : Type} [Ops M] [IsPA M] {B : G.Arena V S}
  {D : G.Level (B.rel 0)} {F : G.Level (B.rel 1)}
  {L : World M D.World} {U : World M F.World}
open LTF.G.TwoLevels (Aux holds put)

theorem reflectTest (B : G.Arena V S) {t : S} {a : V}
    (c : B.cut 1 a) (test : B.test (B.j t) a) :
    ∃ x : B.Tag 0, B.test (B.j t) x.val := by
  let seek : Aux 1 := .ex 0 (.both (.low 0 0) (.pred 0))
  have hit := B.shift seek 0 t (fun _ => a)
  simp [seek,holds,put] at hit
  obtain ⟨u,cu,hu⟩ := hit.mpr ⟨a,c,test⟩
  have e := B.shift (Aux.pred (0 : Fin 1)) 0 t (fun _ => u)
  change B.test t u ↔ B.test (B.j t) (B.h u) at e
  rw [B.fixed u cu] at e
  exact ⟨⟨u,cu⟩,e.mp hu⟩

def RecordNames (B : G.Arena V S) {D : G.Level (B.rel 0)} {F : G.Level (B.rel 1)}
    (A : G.Adj D F (B.up 0)) (U : World M F.World) :=
  ∀ p e i, WF p → ∃ t, (∀ x : B.Tag 1, B.test t x.val ↔ F.Pull (U.atSlot p e i) x) ∧
    (Old U A.inc e → ∃ s, B.j s = t)

theorem Witnesses.ofNames {A : G.Adj D F (B.up 0)} (names : RecordNames B A U) :
    Witnesses U A.inc := by
  rintro p e i wf old ⟨y,hy⟩
  obtain ⟨t,test,pre⟩ := names p e i wf
  obtain ⟨s,rfl⟩ := pre old
  obtain ⟨v,hv,rfl⟩ := F.rep y
  obtain ⟨x,hx⟩ := reflectTest B v.property ((test v).mpr ⟨hv,hy⟩)
  obtain ⟨h,w⟩ := (test (B.up 0 x)).mp hx
  exact ⟨D.cls x ((A.good x).mpr h),w⟩

theorem reflected (A : G.Adj D F (B.up 0)) (lo : L.mem = D.mem)
    (hi : U.mem = F.mem) (map : LabelMap L U A.inc)
    (names : RecordNames B A U) : Slices A L U := by
  apply fromRecords A lo hi
  · apply tarski map A.toLift.inj _ (Witnesses.ofNames names)
    rw [lo,hi]
    exact A.mem_iff
  intro p e i h
  obtain ⟨t,test,_⟩ := names p e i h
  exact ⟨t,test⟩

end LTF.DESCENT
