import LTF.D.Emit

/-! Simultaneous instantiation of an assumption-free open PA derivation.
We close the proof, add empty slots and then specialize from the outside in. -/
namespace LTF.D.Internal.Supply

open Laver.Arith
open Laver.Arith.Term (var)

variable {n m : Nat}

def allSlots (n : Nat) : (k : Nat) → Form (n+k) → Form n
  | 0, p => p
  | k+1, p => allSlots n k (.all p)

theorem generalizeSlots (n k : Nat) (p : Form (n+k)) (h : Proof [] p) :
    Proof [] (allSlots n k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [allSlots]
    exact ih _ (Proof.gen (Γ := []) h)

theorem useSlots (n k : Nat) (p : Form (n+k)) (σ : Laver.Arith.Sub (n+k) m)
    (h : Proof [] ((allSlots n k p).sub (drop n k σ))) :
    Proof [] (p.sub σ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [allSlots, drop] at h
    have d : Proof [] (.all (p.sub (Sub.up (rest σ)))) := ih (.all p) (rest σ) h
    have e := d.spec (σ 0)
    rw [splitSub] at e
    exact e

theorem raiseClosed {p : Form 0} (h : PA p) (σ : Laver.Arith.Sub 0 m) : Proof [] (p.sub σ) := by
  induction m with
  | zero =>
    have e : σ = raise 0 0 := funext fun i => Fin.elim0 i
    rw [e, identitySub]
    exact h
  | succ m ih =>
    have k := (vacuous (ih (fun i => Fin.elim0 i))).fresh
    change Proof [] ((p.sub (fun i => (Fin.elim0 i : Term m))).sub (Sub.shift m)) at k
    rw [composed] at k
    have e : (fun i : Fin 0 => (Fin.elim0 i : Term m).sub (Sub.shift m)) = σ :=
      funext fun i => Fin.elim0 i
    rw [e] at k
    exact k

/-- Alternate slot names are parameters of the proof transformation,
not additional object-language assumptions. -/
theorem instantiate {p : Form n} (h : Proof [] p) (σ : Laver.Arith.Sub n m) :
    Proof [] (p.sub σ) := by
  have all (k : Nat) (q : Form (0+k)) (d : Proof [] q)
      (τ : Laver.Arith.Sub (0+k) m) : Proof [] (q.sub τ) :=
    useSlots 0 k q τ (raiseClosed (generalizeSlots 0 k q d) _)
  have general (k r : Nat) (e : 0+k = r) (q : Form r) (d : Proof [] q)
      (τ : Laver.Arith.Sub r m) : Proof [] (q.sub τ) := by
    subst r
    exact all k q d τ
  exact general n n (Nat.zero_add n) p h σ

end LTF.D.Internal.Supply
