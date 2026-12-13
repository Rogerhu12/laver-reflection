import LTF.A.Reflection
import LTF.A.TruthPA

/-!
# Ground derivations for the exact predicates in RFN

The ground equivalences compare derivability judgments externally.
When a table reaches a specified threshold, we also construct one internal
biconditional and a PA proof of the bounded universal fragment through that
threshold. These proofs do not produce the unrestricted truth equation.
-/

namespace LTF.A
open Laver.Arith (PA Proof Term Form Context empty sigma)
variable {n m : Nat}

/-- Closed instances of an open substitution remain closed instances of
the original formula, including under quantifiers. -/
theorem Ground.substitute {p : Form n} (g : Ground p) (s : Outer.Args n m) :
    Ground (p.sub s) := by
  intro τ h
  rw [Outer.form_comp] at h ⊢
  exact g _ h

theorem Ground.closed {p : Form 0} (g : Ground p) : PA p ↔ p.eval empty := by
  have h := g Outer.ids
  rw [Outer.form_id] at h
  exact ⟨fun d => d.sound empty (by simp [Laver.Arith.Holds]),h⟩

namespace Outer

theorem ground_payload (b a z : Term n) : Ground (payload b a z) :=
  (Ground.payload (.var (0 : Fin 3)) (.var 1) (.var 2)).substitute (three b a z)

theorem ground_truth (b a : Term n) : Ground (truth b a) :=
  (ground_payload b.lift a.lift (.var 0)).ex

theorem payload_ground_iff (b a z : Term 0) :
    PA (payload b a z) ↔ Witness (b.eval empty) (a.eval empty) (z.eval empty) :=
  (ground_payload b a z).closed.trans (payload_spec empty b a z)

theorem truth_ground_iff (b a : Term 0) :
    PA (truth b a) ↔ trSigma1 (b.eval empty) (a.eval empty) :=
  (ground_truth b a).closed.trans (truth_spec empty b a)

theorem truth_num_iff (b a : Nat) :
    PA (truth (.num b) (.num a)) ↔ trSigma1 b a :=
  truth_ground_iff _ _

theorem truth_num_subst {b a : Nat} (hf : formSigma1 b (Code.length a) = true) :
    PA (truth (.num b) (.num a)) ↔ PA (truth (.num (substCode b a)) (.num 0)) := by
  rw [truth_num_iff, truth_num_iff, ← truthGround_iff, ← truthGround_iff]
  exact substGround hf

/-! ### The formation conjunct on arbitrary ground assignments -/

theorem len_num (a : Nat) : PA (len (.num a) (.num (Code.length a))) := by
  by_cases ha : a = 0
  · rw [ha, Code.length_zero]
    exact len_nil
  · rw [← Code.cons_head_tail ha, Code.length_cons]
    let x := Code.head a
    let y := Code.tail a
    have g : PA (len (consT (.num x) (.num y)) (.num (Code.length y+1))) :=
      len_cons_aux _ _ (.num (Code.length y)) _ (.base (.numeral _)) (endDrop_num y)
    have h := Proof.replace (len (.var 0) (.num (Code.length y+1)))
      (norm (Γ:=[]) (consT (.num x) (.num y)))
    rw [Form.inst,Form.inst,len_sub,len_sub] at h
    exact h g

theorem shape_num (b a : Nat) (hf : formSigma1 b (Code.length a) = true) :
    PA (shape (.num b) (.num a)) := by
  obtain ⟨p,rfl⟩ := (formSigma1_iff _ _).mp hf
  apply Proof.exI (.num (Code.length a))
  simp only [Form.inst,Form.and,Form.sub,len_sub,formed_sub,lift_plug]
  exact .pair (len_num a) (form_code _ p)

theorem shape_ground_iff (b a : Term 0) :
    PA (shape b a) ↔ formSigma1 (b.eval empty) (Code.length (a.eval empty)) = true := by
  constructor
  · exact fun h => (shape_spec empty b a).mp (h.sound empty (by simp [Laver.Arith.Holds]))
  · intro hf
    have f := Proof.replace (shape (.var 0) (.num (a.eval empty))) (symm (norm (Γ:=[]) b))
    have g := Proof.replace (shape b.lift (.var 0)) (symm (norm (Γ:=[]) a))
    simp only [Form.inst,shape_sub,lift_plug] at f g
    exact g (f (shape_num _ _ hf))

/-! ### Standard thresholds and actual proof trees -/

theorem sigma_truth_num (k : Nat) :
    PA (truth fixed (.num (Code.cons k 0))) ↔ PA (sigma.inst (.num k)) := by
  rw [fixed, truth_num_iff, trSigma1_period, sigmaGround_iff]

private theorem truth_single_aux (i : Nat) (k : Term 0)
    (h : ∀ j, trSigma1 i (Code.cons j 0) ↔ sigma.eval (Laver.Arith.push j empty)) :
    PA (truth (.num i) (single k)) ↔ PA (sigma.inst k) := by
  rw [truth_ground_iff, single, consT_eval, Form.inst, Ground.sharedSigma.iff_eval,
    Laver.Arith.Sub.pull_plug]
  exact h _

theorem sigma_truth_single (k : Term 0) :
    PA (truth fixed (single k)) ↔ PA (sigma.inst k) :=
  truth_single_aux sigmaBlock.code k trSigma1_sigmaBlock

/-- The *formula* whose universal closure is TruthEquation. -/
def equationBody : Form 1 := .iff (truth fixed (single (.var 0))) sigma

theorem equationBody_all : Form.all equationBody = TruthEquation := rfl

theorem equationBody_inst (k : Term 0) :
    equationBody.inst k = Form.iff (truth fixed (single k)) (sigma.inst k) := by
  unfold equationBody
  change Form.iff ((truth fixed (single (.var 0))).inst k) (sigma.inst k) = _
  rw [Form.inst,truth_sub]
  rfl

/-- A PA biconditional, obtained from two positive derivations for this
specific threshold. A table witness is required. -/
theorem equation_at (k s : Nat) (hs : 1 ≤ s) (h : 2^k ≤ Laver.period s) :
    PA (equationBody.inst (.num k)) := by
  rw [equationBody_inst]
  have p := sigmaGround k s hs h
  have q := (sigma_truth_single (.num k)).mpr p
  exact .pair (.intro (p.more _)) (.intro (q.more _))

/-- A single table supplies every smaller threshold, so bounded enumeration
in PA yields one bounded universal derivation. -/
theorem equation_through (k s : Nat) (hs : 1 ≤ s) (h : 2^k ≤ Laver.period s) :
    PA (.all (.imp (.lt (.var 0) (.num (k+1))) equationBody)) := by
  apply boundedAll equationBody (.num (k+1)) (k+1) (.refl _)
  intro i hi
  exact equation_at i s hs (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hi)) h)

/-- Kernel reduction of the eight-element table supplies a closed test. -/
theorem equation_through_two :
    PA (.all (.imp (.lt (.var 0) (.num 3)) equationBody)) :=
  equation_through 2 3 (by decide) (by decide)

end Outer
end LTF.A
