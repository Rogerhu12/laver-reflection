import LT.Reflection

namespace LTF.B.Order

open Laver.Arith

variable {n m : Nat} {Γ : Context n}

def le (a b : Term n) : Form n := Form.ex (.eq b.lift (.add a.lift (.var 0)))

private theorem under (σ : Sub n m) (a : Term n) :
    a.lift.sub σ.up = (a.sub σ).lift := by
  induction a <;> simp_all [Term.lift, Term.sub, Sub.up]

theorem sub_le (σ : Sub n m) (a b : Term n) :
    (le a b).sub σ = le (a.sub σ) (b.sub σ) := by
  simp only [le, Form.ex, Form.sub, Term.sub, under]
  rfl

private theorem sub_shift (a : Term n) : a.sub (Sub.shift n) = a.lift := by
  induction a <;> simp_all [Sub.shift, Term.sub, Term.lift]

theorem lift_le (a b : Term n) : (le a b).lift = le a.lift b.lift := by
  rw [Form.lift, sub_le, sub_shift, sub_shift]

private theorem plug_lift (a t : Term n) : a.lift.sub (Sub.plug t) = a := by
  induction a <;> simp_all [Term.lift, Term.sub, Sub.plug]

private theorem succ_lift (a : Term n) : a.lift.sub (succSub n) = a.lift := by
  induction a <;> simp_all [Term.lift, Term.sub, succSub]

private theorem plug_zero (t : Term n) :
    (Term.var (n := n+1) 0).sub (Sub.plug t) = t := rfl

/- Equality calculations are derivations via the object equality eliminator. -/
theorem flipEq {a b : Term n} (h : Proof Γ (.eq a b)) : Proof Γ (.eq b a) := by
  have h' := Proof.replace (.eq (.var 0) a.lift) h
  simp only [Form.inst, Form.sub, plug_lift, plug_zero] at h'
  exact h' (.refl a)

theorem chainEq {a b c : Term n} (h : Proof Γ (.eq a b)) (k : Proof Γ (.eq b c)) :
    Proof Γ (.eq a c) := by
  have h' := Proof.replace (.eq a.lift (.var 0)) k
  simp only [Form.inst, Form.sub, plug_lift, plug_zero] at h'
  exact h' h

theorem addEq {a b c d : Term n} (h : Proof Γ (.eq a b)) (k : Proof Γ (.eq c d)) :
    Proof Γ (.eq (.add a c) (.add b d)) := by
  have h' := Proof.replace (.eq (.add a.lift c.lift) (.add (.var 0) c.lift)) h
  have k' := Proof.replace (.eq (.add a.lift c.lift) (.add b.lift (.var 0))) k
  simp only [Form.inst, Form.sub, Term.sub, plug_lift] at h' k'
  exact k' (h' (.refl _))

theorem nextEq {a b : Term n} (h : Proof Γ (.eq a b)) :
    Proof Γ (.eq (next a) (next b)) := addEq h (.refl _)

private theorem indEq (a b : Term (n+1)) (t : Term n)
    (h0 : Proof Γ (.eq (a.sub (Sub.plug (.num 0))) (b.sub (Sub.plug (.num 0)))))
    (hs : Proof (.eq a b :: raiseCtx Γ) (.eq (a.sub (succSub n)) (b.sub (succSub n)))) :
    Proof Γ (.eq (a.sub (Sub.plug t)) (b.sub (Sub.plug t))) :=
  .spec (.mp (.mp (.base (.induction (.eq a b))) h0) (.gen (.intro hs))) t

theorem zeroAdd (x : Term n) : Proof Γ (.eq (.add (.num 0) x) x) := by
  apply indEq (.add (.num 0) (.var 0)) (.var 0) x
  · exact .base (.add0 _)
  · exact chainEq (.base (.addS _ _)) (nextEq (.here _ _))

theorem nextAdd (a b : Term n) : Proof Γ (.eq (.add (next a) b) (next (.add a b))) := by
  have h := indEq (Γ := Γ) (.add (next a.lift) (.var 0)) (next (.add a.lift (.var 0))) b
  simp only [next, Term.sub, plug_lift, succ_lift] at h
  apply h
  · exact chainEq (.base (.add0 _)) (nextEq (flipEq (.base (.add0 _))))
  · exact chainEq (.base (.addS _ _)) (nextEq
      (chainEq (.here _ _) (flipEq (.base (.addS _ _)))))

theorem comm (a b : Term n) : Proof Γ (.eq (.add a b) (.add b a)) := by
  have h := indEq (Γ := Γ) (.add a.lift (.var 0)) (.add (.var 0) a.lift) b
  simp only [Term.sub, plug_lift, succ_lift] at h
  apply h
  · exact chainEq (.base (.add0 _)) (flipEq (zeroAdd _))
  · exact chainEq (.base (.addS _ _)) (chainEq (nextEq (.here _ _)) (flipEq (nextAdd _ _)))

theorem assoc (a b c : Term n) :
    Proof Γ (.eq (.add (.add a b) c) (.add a (.add b c))) := by
  have h := indEq (Γ := Γ) (.add (.add a.lift b.lift) (.var 0))
    (.add a.lift (.add b.lift (.var 0))) c
  simp only [Term.sub, plug_lift, succ_lift] at h
  apply h
  · exact chainEq (.base (.add0 _)) (addEq (.refl _) (flipEq (.base (.add0 _))))
  · exact chainEq (.base (.addS _ _)) (chainEq (nextEq (.here _ _))
      (chainEq (flipEq (.base (.addS _ _))) (addEq (.refl _) (flipEq (.base (.addS _ _))))))

theorem witness {a b : Term n} (w : Term n) (h : Proof Γ (.eq b (.add a w))) :
    Proof Γ (le a b) := by
  apply Proof.exI w
  simp only [Form.inst, Form.sub, Term.sub, plug_lift]
  exact h

theorem refl (a : Term n) : Proof Γ (le a a) := witness (.num 0) (flipEq (.base (.add0 _)))

theorem left (a b : Term n) : Proof Γ (le a (.add a b)) := witness b (.refl _)

theorem right (a b : Term n) : Proof Γ (le b (.add a b)) := witness a (comm a b)


/-- Eliminate the two existential witnesses in sequence, and return their sum.
The two distinct fresh slots are 1 (first gap) and 0 (second gap). -/
theorem trans {a b c : Term n} (h : Proof Γ (le a b)) (k : Proof Γ (le b c)) :
    Proof Γ (le a c) := by
  suffices Proof Γ (.imp (le b c) (le a c)) from .mp this k
  refine Proof.exE h ?_
  rw [Form.lift, Form.sub, sub_le, sub_le, sub_shift, sub_shift, sub_shift]
  apply Proof.intro
  refine Proof.exE (Proof.here (le b.lift c.lift) _) ?_
  rw [lift_le]
  apply witness (.add (.var (Fin.succ 0)) (.var 0))
  have hw : Proof (raiseCtx
      (le b.lift c.lift :: .eq b.lift (.add a.lift (.var 0)) :: raiseCtx Γ))
      (.eq b.lift.lift (.add a.lift.lift (.var (Fin.succ 0)))) := by
    apply Proof.hyp
    refine List.mem_map.mpr ⟨.eq b.lift (.add a.lift (.var 0)), by simp, ?_⟩
    simp only [Form.lift, Form.sub, sub_shift, Term.lift]
  exact chainEq (.here _ _) (chainEq (addEq (hw.more _) (.refl _)) (assoc _ _ _))

end LTF.B.Order
