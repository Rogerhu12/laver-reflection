import LTF.LA34.Rows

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
private theorem changeSlot {n : Nat} (k : Nat) (p : Form (n+k)) (j : Nat)
    (σ τ : Fin n → M) (base : ∀ i : Fin n, i.val ≠ j → σ i = τ i)
    (body : ∀ u v : Fin (n+k) → M, (∀ i : Fin (n+k), i.val ≠ j+k → u i = v i) →
      (sat u p ↔ sat v p)) :
    sat σ (hide n k p) ↔ sat τ (hide n k p) := by
  induction k with
  | zero => exact body σ τ base
  | succ k ih =>
    apply ih (.ex p)
    intro u v same
    rw [sat_ex,sat_ex]
    refine exists_congr fun x => body (ext x u) (ext x v) ?_
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · intro _; rfl
    · intro ne
      exact same l (fun e => ne (congrArg Nat.succ e))

/-- The G visit checks the descriptor, time and trial. The query label
in slot 16 after the fifteen witnesses is unused. -/
theorem visitBot (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit) :
    sat (ext t (ext (bot M) (ext x (ext k (ext z ρ))))) visit := by
  suffices eq : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit ↔
      sat (ext t (ext (bot M) (ext x (ext k (ext z ρ))))) visit from eq.mp h
  unfold visit
  apply changeSlot 15 _ 1
  · intro i h
    match i with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => exact (h rfl).elim
    | ⟨l+2,_⟩ => rfl
  intro u v same
  simp only [tests,parameters,List.foldr,sat_and,sat_read,digitAt,visitTestAt,sat,
    G.UnitPA.Coded.code,D.Internal.consT,D.Internal.Supply.radix,Laver.Arith.next,val,
    same 0 (by decide),
    same 1 (by decide),
    same 2 (by decide),
    same 3 (by decide),
    same 4 (by decide),
    same 5 (by decide),
    same 6 (by decide),
    same 7 (by decide),
    same 8 (by decide),
    same 9 (by decide),
    same 10 (by decide),
    same 11 (by decide),
    same 12 (by decide),
    same 13 (by decide),
    same 14 (by decide),
    same 15 (by decide),
    same 19 (by decide),
    same 23 (by decide)]
  <;> rfl

end LTF.LA34
