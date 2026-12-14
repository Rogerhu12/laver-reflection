import LTF.TOP2.BranchDemand
import LTF.E.CheckedAction

/-!
# Room in the actual checked trial

The top of the original bottom column dominates its internal height.
Thus every command below the reserve fits below the fixed block, and
also below the head of each column of the very same run. The checked
tuple is the input of TOP3.Command.checked, with count K in slot 32.
-/
namespace LTF.TOP2.Branch.Demand
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.D.Internal.Supply (slots Fields trial5 usable radix)
open LTF.E.Coded.PAQuery (openTrial8 pack input ColumnM Digit HeadM sat_read sat_column
  sat_below edge_gap table_of_check)
variable {M : Type} [Ops M] [IsPA M]

theorem columnFloor {H s U t : M} (a : ColumnM H s U) (top : Digit s U H t) : le H t := by
  let P := fun i => le i H → ∀ b, Digit s U i b → le i b
  have defP : Definable P := by
    unfold P le Digit S
    definable
  suffices P H from this (le_refl _) t top
  apply induction_on H defP
  · exact fun _ b _ => zero_le b
  intro i ih hi b atB
  have low := lt_of_lt_of_le (lt_succ_self i) hi
  obtain ⟨x,y,hx,hy,xy⟩ := a i low
  rw [hy.unique atB] at xy
  exact succ_le_of_lt (lt_of_le_of_lt (ih (le_of_lt low) x hx) xy)

private theorem floorAt (η : Fin 33 → M) (ok : sat η slots.checked) :
    lt (η 32) (η 27) ∧ le (η 27) (η 21) := by
  have f := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [Fields.facts,sat_and] at f
  have top : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp f.2.2.1.2.1
  exact ⟨f.1.2.1,columnFloor ((sat_column ..).mp f.2.2.2.1) top⟩

theorem highHead (η : Fin 33 → M) (ok : sat η slots.checked)
    (i : M) (hi : le i (S (η 32))) :
    ∃ t, HeadM (η 26) (η 27) (η 29) i t ∧ lt (η 21) t ∧ lt t (η 26) := by
  have f := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [Fields.facts,sat_and] at f
  have top : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp f.2.2.1.2.1
  have path := f.2.2.2.2.2.1
  rw [usable,sat_below] at path
  obtain ⟨u,hu⟩ := (sat_ex ..).mp (path i (lt_succ.mpr hi))
  obtain ⟨block,tail⟩ := (sat_and ..).mp hu
  have d := (sat_read ..).mp block
  obtain ⟨x,y,dx,dy,gap⟩ := edge_gap _ _ _ _ _ _ ((sat_and ..).mp tail).2
  simp only [radix,Laver.Arith.next,val_lift,val] at d dx dy
  have endX : Digit (η 26) (η 28) (η 27) x := dx
  have start : Digit (η 26) u (num 0) y := dy
  rw [endX.unique top] at gap
  exact ⟨y,⟨u,d,start⟩,gap,start.1⟩

variable (ps : List Fm) (ρ : Fin 8 → M)

theorem unpack {K r : M} (g : Good Trial.cover ρ K r) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧ r = pack (input η) ∧ K = η 32 ∧
      lt (η 32) (η 27) ∧ le (η 27) (η 21) := by
  have tr : sat (ext r (ext K (base ρ))) trial5 :=
    ((sat_and ..).mp ((sat_and ..).mp g).1).1
  have h : sat (Trial.scene ρ K r) trial5.lift.lift.lift := by
    rw [Trial.scene,sat_lift,sat_lift,sat_lift]
    exact tr
  obtain ⟨η,ok,trial,count⟩ := openTrial8 _ h
  exact ⟨η,ok,trial,count,floorAt η ok⟩

theorem checked (bad : SatCtx (base ρ) I.Schedule.bad) (k n : M) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧
      Good Trial.cover ρ (η 32) (pack (input η)) ∧
      E.Coded.PAQuery.Checked.Spec (η 26) (η 25) ∧
      lt (amount ps ρ k n) (η 32) ∧ lt (η 32) (η 27) ∧ le (η 27) (η 21) ∧
      ∀ i, le i (S (η 32)) → ∃ t, HeadM (η 26) (η 27) (η 29) i t ∧
        lt (depth ps ρ k) t ∧ lt t (η 26) := by
  obtain ⟨K,r,h,g,_⟩ := supply ps ρ bad k n
  obtain ⟨η,ok,trial,count,high,low⟩ := unpack ρ g
  rw [trial,count] at g
  rw [count] at h
  refine ⟨η,ok,g,table_of_check η slots ok,h,high,low,?_⟩
  intro i hi
  obtain ⟨t,head,gap,small⟩ := highHead η ok i hi
  have below : lt (depth ps ρ k) (η 32) := lt_of_le_of_lt (le_add_right _ _) h
  exact ⟨t,head,lt_trans (lt_trans below high) (lt_of_le_of_lt low gap),small⟩

#print axioms columnFloor
#print axioms highHead
#print axioms unpack
#print axioms checked
end LTF.TOP2.Branch.Demand
