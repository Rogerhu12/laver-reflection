import LTF.E.CellCode
import LTF.D.Window

/-! Reading a positive cell from the checked band in a trial window. -/
namespace LTF.E.Coded

open Laver.Arith

private theorem increasingSix (a : Fin 6 → Nat)
    (steps : a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5)
    (i j : Fin 6) (hij : i < j) : a i < a j := by
  have cases6 (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases6 j with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The check starts strictly above the base, so the inclusive lower
bound for the decoded cell is the successor of the base. -/
theorem bandCell {n : Nat} (ρ : Env n) (u : D.Internal.Band n) (s M base T t : Term n)
    (h : (u.cellF s M base T t).eval ρ) :
    ∃ p a, u.code.eval ρ = encode (.pos p a) ∧
      (Cell.pos p a).Valid (base.eval ρ + 1) (t.eval ρ) := by
  simp only [D.Internal.Band.cellF, D.Internal.Band.inc, Form.eval_and, Form.eval] at h
  obtain ⟨hp,ha,steps,hf,_⟩ := h
  let a : Fin 6 → Nat := fun i => match i.val with
    | 0 => u.a.eval ρ
    | 1 => u.b.eval ρ
    | 2 => u.c.eval ρ
    | 3 => u.d.eval ρ
    | 4 => u.e.eval ρ
    | _ => u.f.eval ρ
  exact ⟨u.p.eval ρ,a,rfl,hp,ha,increasingSix a steps,hf⟩

end LTF.E.Coded
