import LTF.LT1.Timing
import LTF.LT1.Seen
import LTF.E.InternalFields
import LTF.LT1.Action
import LTF.LT1.Transport

/-! Specialize the two checked-table lemmas at the slots of the
current trial. No action, visit, or restriction law is an input. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded (start visit parameters tests)
open LTF.D.Internal.Supply (hide slots)
open LTF.E.Coded.PAQuery

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

omit [IsPA M] in
private theorem andTests (σ : Fin n → M) (p : Form n) (ps : List (Form n)) :
    sat σ (tests (p :: ps)) ↔ sat σ p ∧ sat σ (tests ps) :=
  sat_and σ p (tests ps)

private theorem unpackParameters (d : E.Coded.Data M) (t : M)
    (ht : t = E.Coded.PAQuery.pack d) :
    Gets t (num 0) d.s ∧ Gets t (num 1) d.H ∧ Gets t (num 2) d.M ∧
    Gets t (num 3) d.B ∧ Gets t (num 4) d.P ∧ Gets t (num 5) d.X ∧
    (num 0 : M) = num 0 := by
  subst t
  let f : Fin 8 → M := ext d.s (ext d.H (ext d.M (ext d.B (ext d.P
    (ext d.X (ext d.left (ext d.right Fin.elim0)))))))
  exact ⟨gets_pack f 0,gets_pack f 1,gets_pack f 2,gets_pack f 3,
    gets_pack f 4,gets_pack f 5,rfl⟩

/-- Read each of columns 2, 3, 4 and J from the very same trial.
No total digit function or fresh choice of the path is required. -/
theorem actualVisit (ρ : Fin 8 → M)
    (trial : sat ρ I.Trial.atTriple.lift.lift.lift)
    (lo : lt (num 149) (answer (val ρ start)))
    (hi : le (answer (val ρ start)) (S (ρ 4))) :
    ∃ y z, sat (LW.atRead ρ y z) visit := by
  obtain ⟨σ,ok,packed,n⟩ := openTrial8 ρ trial
  rw [n] at hi
  let J := answer (val ρ start)
  have enough (i : Nat) (e : i < 149) : le (num i) (S (val σ slots.count)) :=
    le_trans (le_of_lt (lt_trans (num_lt.mpr e) lo)) hi
  obtain ⟨l,lcut⟩ := trial_head σ slots ok (enough 2 (by decide))
  obtain ⟨_,O,ho,_⟩ := trial_head σ slots ok (enough 3 (by decide))
  obtain ⟨_,U,hu,_⟩ := trial_head σ slots ok (enough 4 (by decide))
  obtain ⟨_,T,ht,_⟩ := trial_head σ slots ok hi
  let L := (Certified.table_of_check σ slots ok).table.laws
  let d := input σ
  let c := pair (num 0) (pair l (num 0))
  let z := LW.address c (ρ 3) O U d.P
  let τ := LW.atRead ρ (num 0) z
  let η : Fin 24 → M := ext l (ext c (ext T (ext U (ext O (ext d.X
    (ext d.P (ext d.B (ext d.M (ext d.H (ext d.s τ))))))))))
  obtain ⟨w,hw⟩ := Certified.Arrival.arrival σ slots ok L lo hi η (.var 10) (.var 9) (.var 8) (.var 7)
    (.var 4) (.var 3) (.var 0) (.var 2) rfl rfl rfl rfl ho hu lcut ht
  obtain ⟨A,C,Y,test⟩ := seenTest (ext w η) (.var 11) (.var 10) (.var 9)
    (.var 8) (.var 5) (.var 4) (.var 1) (.var 3) (.var 0) L hw
  have gc : Gets c (num 1) l := by
    rw [numeral 0]
    exact gets_next _ (gets_first _ _)
  have rd : Digit (pow d.s (S d.H)) d.X (τ 0) T := by
    rw [show τ 0 = J from timeAt ρ (num 0) z]
    exact ht
  refine ⟨num 0,z,?_⟩
  simp only [visit,hide,sat_ex,andTests,parameters,G.UnitPA.Coded.sat_read,
    E.Coded.PAQuery.sat_read]
  exact ⟨d.s,d.H,d.M,d.B,d.P,d.X,O,U,T,c,l,w,A,C,Y,
    unpackParameters d _ packed,Eq.refl _,gc,rd,test,Eq.refl _⟩

#print axioms actualVisit
end LTF.LT1