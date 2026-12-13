import LTF.G.UnitCode

/-! Decoding the path used by the cut. These lemmas concern ordinary
trials. The PA existence sequent is proved separately. -/
namespace LTF.G.UnitPA.Coded
open Laver Laver.Arith
open Laver.Certificate (digit)
open D.Internal (action_eval read_eval below_eval)
open D.Internal.Supply (adjacent)
variable {n : Nat}

def trajectory (s P x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => act s P (trajectory s P x i)

theorem digits (s P x j y : Nat) (hs : 0 < s) :
    (∃ w, digit s w 0 = x ∧ digit s w j = y ∧
      ∀ i, i < j → act s P (digit s w i) = digit s w (i+1)) ↔
    (∀ i, i ≤ j → trajectory s P x i < s) ∧ trajectory s P x j = y := by
  constructor
  · rintro ⟨w,a,b,f⟩
    have e (i : Nat) (hi : i ≤ j) : trajectory s P x i = digit s w i := by
      induction i with
      | zero => exact a.symm
      | succ i ih => rw [trajectory, ih (Nat.le_of_succ_le hi), f i hi]
    refine ⟨fun i hi => ?_,(e j (Nat.le_refl _)).trans b⟩
    rw [e i hi]
    exact Nat.mod_lt _ hs
  · rintro ⟨small,rfl⟩
    let f := fun i => if i ≤ j then trajectory s P x i else 0
    let w := Certificate.pack s f (j+1)
    have hf : ∀ i, f i < s := by
      intro i
      unfold f
      split
      · exact small i ‹_›
      · exact hs
    have e (i : Nat) (hi : i ≤ j) : digit s w i = trajectory s P x i :=
      (Certificate.pack_digit hs f (j+1) hf i (Nat.lt_succ_of_le hi)).trans (ite_eq_left hi)
    refine ⟨w,e 0 (Nat.zero_le _),e j (Nat.le_refl _),?_⟩
    intro i hi
    rw [e i (Nat.le_of_lt hi), e (i+1) hi, trajectory]

theorem orbit_spec (ρ : Env n) (s M P j x y : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hp : P.eval ρ < 2^s.eval ρ) :
    (orbit s M P j x y).eval ρ ↔
      (∀ i, i ≤ j.eval ρ → trajectory (s.eval ρ) (P.eval ρ) (x.eval ρ) i < s.eval ρ) ∧
      trajectory (s.eval ρ) (P.eval ρ) (x.eval ρ) (j.eval ρ) = y.eval ρ := by
  rw [← digits _ _ _ _ _ hs]
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [orbit, tests, List.foldr, Form.eval_ex, Form.eval_and, below_eval,
     adjacent, read_eval, action_eval, Form.eval, Term.eval_lift,
     Laver.Arith.next, Term.eval, and_true]
  apply exists_congr
  intro w
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  refine imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,b,rfl,rfl,_,_,e⟩
    exact e
  · intro e
    exact ⟨_,_,rfl,rfl,Nat.mod_lt _ hs,Nat.mod_lt _ hs,e⟩

#check orbit_spec
#print axioms orbit_spec
end LTF.G.UnitPA.Coded
