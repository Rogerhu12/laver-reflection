import LTF.LA34.Rows

/-! A common empty member precludes a Kuratowski pair. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (cellBelow number_below truthTag reading visit tests parameters sat_read)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)
open Coordinates (digitAt visitTestAt orbitAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 460000
variable {M : Type} [Ops M]

variable [IsPA M]

omit [IsPA M] in
private theorem twoAt (k : Nat) (σ : Fin (8+k) → M) (s : Form 10) (i j : Fin (8+k)) :
    sat σ (Raw.two k s i j) ↔
    sat (ext (σ i) (ext (σ j) (fun l => σ (param k l)))) s := by
  rw [Raw.two, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v s)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) t <;> rfl

theorem botWell (ρ : Fin 8 → M) (s : Form 10)
    (nil : ∀ y, ¬ sat (ext y (ext (bot M) ρ)) s) :
    sat (ext (num 1) ρ) (Raw.well s) := by
  have e : (num 1 : M) = bot M := B.HeadCheck.numCons 0 0
  rw [e]
  simp only [Raw.well, sat, sat_ex, sat_and, twoAt 2, twoAt 3, twoAt 4]
  intro bad
  obtain ⟨z,hz,step⟩ := bad
  obtain ⟨y,_,h⟩ := step (bot M) hz
  exact nil y h

omit [IsPA M] in
theorem noPairs (ρ : Fin 8 → M) (s : Form 10)
    (nil : ∀ y, ¬ sat (ext y (ext (bot M) ρ)) s)
    (botIn : ∀ y z, sat (ext y (ext z ρ)) s → sat (ext (bot M) (ext z ρ)) s)
    (x y z : M) :
    ¬ sat (ext z (ext x (ext y ρ))) (Raw.reads s 3 0 1 2) := by
  intro h
  simp only [Raw.reads, Raw.double, sat_ex, sat_and, sat, sat_iff, Nat.reduceAdd, twoAt 4, twoAt 7] at h
  obtain ⟨w,_,a,b,ha,hb,hw⟩ := h
  have inA : sat (ext x (ext a ρ)) s :=
    (ha x).mpr (fun hn => (hn rfl).elim)
  have inB : sat (ext x (ext b ρ)) s :=
    (hb x).mpr (fun hn => (hn rfl).elim)
  have inW : sat (ext a (ext w ρ)) s :=
    (hw a).mpr (fun hn => (hn rfl).elim)
  have eq : bot M ≠ a → bot M = b := (hw (bot M)).mp (botIn a w inW)
  have ne : bot M ≠ a := by
    intro e
    rw [← e] at inA
    exact nil x inA
  rw [← eq ne] at inB
  exact nil x inB

end LTF.LA34
