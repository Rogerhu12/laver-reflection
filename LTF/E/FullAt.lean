import LTF.E.QueryLaw

/-! Interpretation of the time certificate at the stored anchor.
Both qualification bits and the actual eligibility test follow from
the finite construction, without assuming that a query was made. -/
namespace LTF.E.Coded
open Laver Laver.Arith Laver.Columns
open LTF.I

variable {p len : Nat} {u : Fin 6 → Nat} {d : Data Nat}

theorem Input.bits (t : Input d len p u) (k : Nat) (hk : 165 ≤ k) (hl : k ≤ len) :
    cellFull d.s d.H d.base (d.binary (.pos p u)) (d.path k) := by
  let M := graphSlots d.s d.floor
  have sy := tailSync t.chain (by omega)
  have dom := trialDomain t.chain t.height (by omega) t.small
  have h₀ := (sy.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)
  have hp : M.ok (afterThree d.path 0 0) ((),Cell.pos p u,d.limit) :=
    ⟨trivial,⟨h₀,dom.small⟩,⟨h₀,dom.large⟩⟩
  have gr := (cellAtom d.s d.floor).rules M t.height (topTest _ 1)
    (Cell.slotOrder (Nat.succ_pos _)) (fun _ => rfl)
  have bd := Cell.bounds (s := d.s) (B := d.base) (H := d.H) Cell.slotsProjection
  have q := sync_full (k := k-3) sy hp gr trivial bd.back bd.safe (by decide) t.height
    (dom.large.front (Nat.le_of_lt h₀)) dom.large.2.2.2 dom.witness
    (show 162 ≤ k-3 by omega) (by omega)
  have e : afterThree d.path (k-3) = d.path k := by
    rw [afterThree, show 3+(k-3) = k by omega]
  rw [e] at q
  exact q

theorem Input.full (t : Input d len p u) (ρ : Env 8)
    (r : ρ 3 = d.trialCode) (l : ρ 4 + 1 = len) (Z k : Nat)
    (h : restriction.fullAt.eval (push k (push Z ρ))) :
    Z = d.recordCode ∧ cellFull d.s d.H d.base (d.binary (.pos p u)) (d.path k) := by
  change fullAt.eval _ at h
  simp only [fullAt, Form.eval_and, Form.eval_lift, record_exact ρ Z r,
    Form.eval, Nat.not_lt, Term.eval_lift] at h
  change Z = d.recordCode ∧ 165 ≤ k ∧ k ≤ ρ 4 + 1 at h
  rw [l] at h
  exact ⟨h.1,t.bits k h.2.1 h.2.2⟩

end LTF.E.Coded
