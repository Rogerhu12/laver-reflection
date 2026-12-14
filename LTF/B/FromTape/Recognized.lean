import LTF.B.FromTape.Import

/-! Isolate the exact remaining question if no upper tape is supplied.
The forward direction below cannot use the caller's old b,a to feed
Recode. It first recovers the fixed block and its singleton parameter,
then checks both independent premises at that assignment. -/
namespace LTF.B.FromTape.Period
open Laver.Arith (Form Proof)
open LTF.I.Direct
open LTF.A.Model
open LTF.A.Model.Sequence (Instance e_inst e_form stable_slot)
open LTF.A.Outer (fixed single instanceGraph)
variable {M : Type} [Ops M]

def Input (u : M) := ∃ b a, Instance b a u

def Packed (u v : M) :=
  sat (ext u (ext v Fin.elim0)) (I.Translation.special (.var 0) (.var 1))

def OnPeriod : Prop := Proof [] (.imp (I.Translation.recognized (.var 1))
  (.imp independent.translate (.imp independent.proof result)))

/-- On a recognized input the ordinary disjunct is unavailable. -/
theorem packed_iff (ρ : Fin 5 → M) (m : Marked (ρ 1)) :
    sat ρ result ↔ ∃ e v, Packed (ρ 1) v ∧ Accepted e v := by
  rw [result_iff]
  apply exists_congr
  intro e
  apply exists_congr
  intro v
  suffices r : sat (ext (ρ 1) (ext v Fin.elim0)) I.fixedBackend.translate ↔
      Packed (ρ 1) v from and_congr r Iff.rfl
  change sat (ext (ρ 1) (ext v Fin.elim0))
    (I.Translation.select I.Translate.ordinary (.var 0) (.var 1)) ↔ Packed (ρ 1) v
  rw [I.Translation.select,sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have absent := ((sat_and ..).mp (h no)).1
    rw [sat,marked_iff] at absent
    exact absent m
  · exact fun h no => False.elim (no h)

variable [IsPA M]

theorem marked_input {u : M} (m : Marked u) : Input u := by
  let η := ext u (M := M) Fin.elim0
  obtain ⟨k,hk⟩ := (sat_ex ..).mp (show sat η
    (.ex (instanceGraph fixed (LTF.A.Outer.single (.var 0)) (.var 1))) from m)
  exact ⟨_,_,A.Model.Sequence.convert (ext k η) fixed (LTF.A.Outer.single (.var 0)) (.var 1) hk⟩

/-- This step uses the exact trace and proof equivalences. In particular,
the proof number is d both before and after changing the assignment. -/
theorem recode_at (recoder : Recode independent implementation)
    (ρ : Fin 5 → M) (instanceOK : Input (ρ 1))
    (tr : sat ρ independent.translate) (proof : sat ρ independent.proof) : sat ρ result := by
  obtain ⟨b,a,inst⟩ := instanceOK
  let δ := ext (ρ 2) (ext a (ext b Fin.elim0))
  let η := ext (ρ 0) (ext (ρ 1) δ)
  have shape : sat δ independent.shape := by
    apply (e_form δ (stable_slot (by decide : 0 < 3)) (stable_slot (by decide : 1 < 3))).mpr
    exact ⟨ρ 1,inst⟩
  have actual : sat η independent.inst :=
    (e_inst η (stable_slot (by decide : 0 < 5)) (stable_slot (by decide : 1 < 5))
      (stable_slot (by decide : 3 < 5))).mpr inst
  have tr' := (Translate.translate_iff η).mpr ((Translate.translate_iff ρ).mp tr)
  have pf' := (Source.proof_iff η).mpr ((Source.proof_iff ρ).mp proof)
  have h := sound recoder η
  rw [sat] at h
  have shaped : sat η independent.shape.lift.lift :=
    (sat_lift ..).mpr ((sat_lift ..).mpr shape)
  have chosen : sat η result := h shaped actual tr' pf'
  exact (result_iff ρ).mpr ((result_iff η).mp chosen)

theorem necessary (h : Recode independent implementation) : OnPeriod := by
  apply close_five
  intro D ops pa ρ
  rw [sat,marked_iff]
  intro m
  rw [sat]
  intro tr
  rw [sat]
  exact recode_at h ρ (marked_input m) tr

theorem sufficient (h : OnPeriod) : Recode independent implementation := by
  unfold Recode
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro _
  rw [sat]
  intro _
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  by_cases m : Marked (ρ 1)
  · have use := sound h ρ
    rw [sat,marked_iff] at use
    exact use m tr proof
  · have use := sound ordinaryProof ρ
    rw [sat,sat,marked_iff] at use
    exact use m tr proof

theorem recode_iff : Recode independent implementation ↔ OnPeriod :=
  ⟨necessary,sufficient⟩

theorem withUpper (c : UpperInput) : OnPeriod := necessary (hc c)

#check packed_iff
#check recode_iff
#print axioms recode_at
#print axioms recode_iff
#print axioms withUpper
end LTF.B.FromTape.Period
