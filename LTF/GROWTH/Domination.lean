import LTF.GROWTH.Outcome

/-! Fix the verifier and its parameter code in the actual PA formula.
Only the original program, proof, translation and substitution witnesses
occur in its premise. -/
namespace LTF.GROWTH.Program
open Laver.Arith (BForm PA)
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E Stable stable_tag st_more st_nil stable_slot stable_cons e_records)
open LaverReflection (slot N tag cons)
open Machine (verifier)
variable {M : Type} [Ops M]

def arguments (p e r s q : M) :=
  ext e (ext r (ext (pair e (num 0)) (ext p (ext q (ext s Fin.elim0)))))

theorem changeSlots (s q e r : M) (p : Nat)
    (h : E (ext r (ext e (ext q (ext s Fin.elim0))))
        (bindsThree (slot 0) (N p) (cons (slot 2) (N 0)) (slot 3))) :
    E (ext r (ext (pair e (num 0)) (ext (num p) (ext q (ext s Fin.elim0)))))
      (bindsThree (slot 0) (slot 2) (slot 3) (slot 4)) := by
  have numStable (n j : Nat) : Stable n (N j) := ⟨by intros; rfl⟩
  have hl : Stable 4 (tag 3 [cons (slot 2) (N 0),N 3,N p,slot 3]) :=
    stable_tag _ (st_more (stable_cons (stable_slot (by decide : 2 < 4)) (numStable ..))
      (st_more (numStable ..) (st_more (numStable ..)
        (st_more (stable_slot (by decide : 3 < 4)) st_nil))))
  have hr : Stable 5 (tag 3 [slot 3,N 3,slot 2,slot 4]) :=
    stable_tag _ (st_more (stable_slot (by decide : 3 < 5))
      (st_more (numStable ..) (st_more (stable_slot (by decide : 2 < 5))
        (st_more (stable_slot (by decide : 4 < 5)) st_nil))))
  obtain ⟨g,k⟩ := (sat_and ..).mp h
  let ρ := ext r (ext e (ext q (ext s Fin.elim0)))
  let σ := ext r (ext (pair e (num 0)) (ext (num p) (ext q (ext s Fin.elim0))))
  exact (sat_and ..).mpr ⟨(e_records σ hr).mpr ((e_records ρ hl).mp g),k⟩

variable [IsPA M]

theorem readRecords {v : BForm 4} (ρ : Fin 6 → M)
    (h : sat ρ (Record.records v (slot 5) 6)) : Unpacked.Complete v (ρ 0) := by
  obtain ⟨k₀,p⟩ := (sat_ex ..).mp ((sat_and ..).mp h).2
  obtain ⟨pos,step⟩ := (sat_and ..).mp p
  refine ⟨k₀,pos,?_⟩
  intro k hk
  obtain ⟨t,ht⟩ := (sat_ex ..).mp (step k (not_lt_of_le hk))
  obtain ⟨level,all⟩ := (sat_and ..).mp ht
  let σ := ext t (ext k (ext k₀ ρ))
  refine ⟨t,(qAt_iff σ (slot 7) (slot 8)).mp level,?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := (sat_ex ..).mp (all x (lt_succ.mpr hx))
  obtain ⟨ltC,ok⟩ := (sat_and ..).mp hc
  exact ⟨c,ltC,(Record.accepts_iff v (ext c (ext x σ)) (slot 5) (slot 9) (slot 10)).mp ok⟩

theorem ofRecords {P : Transfer.Prf} (d : PA (Unpacked.Bound verifier P)) :
    PA (domination P) := by
  apply completeness
  intro A _ _
  rw [domination,consequence_iff]
  intro lt s q g a e r sub
  let p := Unpacked.code verifier
  have available := (consequence_iff (Unpacked.claim verifier) P).mp
    (sound d Fin.elim0) lt s q g a
  have input := changeSlots s q e r p sub
  have result := available (num p) (pair e (num 0)) r input e
    ((sat_and ..).mpr ⟨rfl,rfl⟩)
  exact display (ext r (ext e (ext q (ext s Fin.elim0))))
    (readRecords (v := verifier) (arguments (num p) e r s q) result)

#check (ofRecords (P := HUGE.prfHuge) :
  PA (Unpacked.Bound verifier HUGE.prfHuge) → PA (domination HUGE.prfHuge))
#print axioms changeSlots
#print axioms ofRecords
end LTF.GROWTH.Program
