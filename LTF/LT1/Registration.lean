import LTF.LT1.Timing
import LTF.LT1.Seen
import LTF.E.ComparePA

/-! Recover a constant-test visit from the checked trial at the
answer time determined by the upper raw relation. The two source
columns and the cut are at indices 3, 4 and 2 of this same trial. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA.Coded (start visit parameters tests)
open LTF.D.Internal.Supply (hide slots)
open LTF.E.Coded.PAQuery
open LTF.E.Coded.PAQuery.Arrival

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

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

private theorem makeVisit (ρ : Fin 8 → M) (d : E.Coded.Data M)
    (packed : ρ 3 = E.Coded.PAQuery.pack d)
    (laws : ActionLaws d.s d.M) (hs : lt (num 0) d.s)
    (J O U l w A C Y : M) (time : J = answerM (val ρ start))
    (hl : le l d.s)
    (seen : Seen laws d.H d.B O U l (blockAt d.s d.H d.X J) w A C Y) :
    ∃ y z, sat (LW.atRead ρ y z) visit := by
  let c := pair (num 0) (pair l (num 0))
  let z := LW.address c (ρ 3) O U d.P
  let τ := LW.atRead ρ (num 0) z
  have gc : Gets c (num 1) l := by
    rw [numeral 0]
    exact gets_next _ (gets_first _ _)
  let T := blockAt d.s d.H d.X J
  have rd : Digit (pow d.s (S d.H)) d.X (τ 0) T := by
    have e : τ 0 = J := (timeAt ρ (num 0) z).trans time.symm
    rw [e]
    exact digit (pow_pos hs _) _ _
  refine ⟨num 0,z,?_⟩
  simp only [visit,hide,sat_ex,andTests,parameters,G.UnitPA.Coded.sat_read,
    E.Coded.PAQuery.sat_read]
  refine ⟨d.s,d.H,d.M,d.B,d.P,d.X,O,U,T,c,l,w,A,C,Y,
    unpackParameters d _ packed,Eq.refl _,gc,rd,?_,Eq.refl _⟩
  exact seenTest _ _ _ _ _ _ _ _ _ _ _ _ _ hs seen hl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem actualVisit (ρ : Fin 8 → M) (trial : sat ρ I.Trial.atTriple.lift.lift.lift)
    (lo : lt (num 149) (answerM (val ρ start)))
    (hi : le (answerM (val ρ start)) (S (ρ 4))) :
    ∃ y z, sat (LW.atRead ρ y z) visit := by
  obtain ⟨σ,ok,packed,n⟩ := openTrial8 ρ trial
  rw [n] at hi
  let laws := (table_of_check σ slots ok).table.laws
  have checked := Arrival.trial σ slots ok laws
  obtain ⟨w,A,C,Y,seen⟩ := Arrival.build checked lo hi
  let d := input σ
  exact makeVisit ρ d packed laws checked.pos (answerM (val ρ start))
    (blockAt d.s d.H d.X (num 3)) (blockAt d.s d.H d.X (num 4))
    (path d.s d.H d.X (num 2) (num 0)) w A C Y rfl
    (le_of_lt (digit checked.pos (blockAt d.s d.H d.X (num 2)) (num 0)).1) seen

end LTF.LT1
