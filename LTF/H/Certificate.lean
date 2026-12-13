import LTF.H.Emit
import LTF.H.Length
import LTF.A.SubInterpret

/-! # Recovering the output of each internal substitution row

A numeral row can be used at any local depth. A term or matrix row is
used at its recorded depth and with the fixed assignment. In all three
cases the output in the conclusion is the output stored on the tape. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M]

private theorem cert_def (a : M) : Definable₄ (Inst.Cert a) := by
  have dv : Definable (Inst.Valid a) := by
    refine ⟨[a], fun ρ h => ?_⟩
    obtain ⟨i,hi⟩ := h a (by simp)
    let t := A.SG.validG (.var (param 1 i)) (.var (slot (0 : Fin 1)))
    refine ⟨t.out, fun e => ?_⟩
    change Inst.test (join ρ e) t ↔ _
    unfold t
    rw [Inst.test_valid, tv_var, tv_var, join_param, join_slot, hi]
  unfold Definable₄ Inst.Cert
  apply dp_ex
  apply dp_and
  · exact app₁ dv (dt_var 0)
  · unfold Inst.Has Inst.key
    apply dp_bit
    · exact dt_var _
    · repeat' first | apply dt_pair | apply dt_var

private theorem dp_cert {n : Nat} {a : M} {k x d y : (Fin n → M) → M}
    (hk : DT k) (hx : DT x) (hd : DT d) (hy : DT y) :
    DP (fun e => Inst.Cert a (k e) (x e) (d e) (y e)) :=
  app₄ (cert_def a) hk hx hd hy

/-- Express the induction predicate using only the single number encoding
a row. Its arities are fixed even for a nonstandard tape. -/
private def Recorded (a r : M) := Supports a (fun k xs => r = pack k xs)

private theorem recorded_def (a : M) : Definable (Recorded a) := by
  unfold Definable Recorded Supports pack
  simp only [List.foldr]
  repeat' first
    | apply dp_drops | apply dp_cert
    | apply dp_and | apply dp_all | apply dp_imp | apply dp_eq
    | apply dt_var | apply dt_const | apply dt_pair

theorem Step.numeral {R : Prior M} {v t : M} (st : Step R (pack 1 [v,t])) :
    NumeralStep R v t := by
  have inj {x y z w : M} : pair x y = pair z w ↔ x = z ∧ y = w :=
    ⟨pair_inj, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp [Step, pack, inj, num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,h⟩ := st
  exact h

private theorem record_step (a : M) (R : Prior M) (r : M) (st : Step R r)
    (ih : ∀ k xs, R k xs → Recorded a (pack k xs)) : Recorded a r := by
  have prev : Supports a R :=
    ⟨fun b j t h => (ih _ _ h).1 b j t rfl,
     fun v t h => (ih _ _ h).2.1 v t rfl,
     fun d x y h => (ih _ _ h).2.2.1 d x y rfl,
     fun d x y h => (ih _ _ h).2.2.2 d x y rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro b j t rfl
    rcases st.drop with ⟨rfl,rfl⟩ | ⟨x,z,i,rfl,rfl,h⟩
    · exact drops_start _
    · exact drops_next x (prev.1 z i t h)
  · rintro v t rfl
    exact prev.numeral st.numeral
  · rintro d x y rfl
    exact prev.term st.term
  · rintro d x y rfl
    exact prev.bd st.bd

theorem Checked.cert {B c l a k p q : M} (tape : Checked B c l)
    (root : Seen B c l 3 [a,k,p,q]) : Inst.Cert a (num 2) p k q := by
  have h := tape.induct (recorded_def a) (record_step a) root
  exact h.2.2.2 k p q rfl

end LTF.H
