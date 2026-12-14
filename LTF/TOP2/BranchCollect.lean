import LTF.TOP2.LanguageSeparation

/-!
# Collection of witnesses for any fixed formula

The outer universal quantifier supplies a possible output.
The inner existential reuses its slot to ask for an output
in one set chosen before the input or output was given.
No functionality or totality of the matrix is assumed.
-/
namespace LTF.TOP2.Branch

open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
variable {α : Type} {r : α → α → Prop}

def Collect (r : α → α → Prop) (R : α → α → Prop) :=
  ∀ a, ∃ b, ∀ x y, r x a → R x y → ∃ z, r z b ∧ R x z

def Collects (r : α → α → Prop) (p : Fm) :=
  ∀ θ, Collect r (fun x y => Holds r (setAt (setAt θ 0 x) 1 y) p)

namespace Collects

def body (p : Fm) : Fm :=
  let i := span p + 2
  let k := i + 1
  .all i (exF k (.all 0 (.all 1 (.imp (.mem 0 i) (.imp p (exF 1 (andF (.mem 1 k) p)))))))

def formula (p : Fm) := close (body p)

theorem closed (p : Fm) (v : Nat) : (formula p).free v = false :=
  close_free _ v

private theorem unbind {p : Fm} {θ : Nat → α} {k : Nat}
    (h : Holds r θ (bindBelow p k)) : Holds r θ p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [bindBelow] at h
    split at h
    · have same : setAt θ k (θ k) = θ := by
        funext i
        by_cases e : i = k <;> simp [setAt,e]
      have u : Holds r (setAt θ k (θ k)) (bindBelow p k) := h (θ k)
      rw [same] at u
      exact ih u
    exact ih h

theorem read {p : Fm} (valid : B.Valid r (formula p)) : Collects r p := by
  intro θ D
  let i := span p + 2
  let k := i + 1
  have h : Holds r θ (body p) := unbind (k := span (body p)) (valid θ)
  have ex : Holds r (setAt θ i D) (exF k (.all 0 (.all 1
      (.imp (.mem 0 i) (.imp p (exF 1 (andF (.mem 1 k) p))))))) := h D
  rw [B.holds_exF] at ex
  obtain ⟨C,row⟩ := ex
  let σ := setAt (setAt θ i D) k C
  refine ⟨C,?_⟩
  intro x y hx test
  have i0 : i ≠ 0 := by unfold i; omega
  have i1 : i ≠ 1 := by unfold i; omega
  have k0 : k ≠ 0 := by unfold k; omega
  have k1 : k ≠ 1 := by unfold k i; omega
  have ik : i ≠ k := by unfold k; omega
  let τ := setAt (setAt σ 0 x) 1 y
  have atArg (z : α) : Holds r (setAt (setAt σ 0 x) 1 z) p ↔
      Holds r (setAt (setAt θ 0 x) 1 z) p := by
    apply B.Fm.holds_congr p
    intro j hj
    have small : j < span p := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [above ge] at hj
      contradiction
    have ji : j ≠ i := by unfold i; omega
    have jk : j ≠ k := by unfold k i; omega
    simp only [σ,setAt,ite_eq_right jk,ite_eq_right ji]
  have src : Holds r τ (.mem 0 i) := by simpa [Holds,τ,σ,setAt,i0,i1,ik] using hx
  have ans : Holds r τ (exF 1 (andF (.mem 1 k) p)) := row x y src ((atArg y).mpr test)
  rw [B.holds_exF] at ans
  obtain ⟨z,q⟩ := ans
  have same : setAt τ 1 z = setAt (setAt σ 0 x) 1 z := by
    funext j
    by_cases eq : j = 1 <;> simp [τ,setAt,eq]
  rw [same,B.holds_andF] at q
  exact ⟨z,by simpa [Holds,σ,setAt,k0,k1] using q.1,(atArg z).mp q.2⟩

#print axioms read
end Collects
end LTF.TOP2.Branch
