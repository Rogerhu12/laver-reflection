import LTF.A.AssignmentAccess
import LTF.I.Consequence

namespace LTF.I.Translate.PrefixPA
open Laver.Arith (Term Form Context Proof)
open A.Model
variable {M : Type} [Ops M] [IsPA M] {n : Nat} {Γ : Context n}

def Accept (k m a : M) : Prop := ∃ z, Drops z k a ∧ Holds m z

theorem zero (m a : M) : Accept (num 0) m a ↔ Holds m a := by
  constructor
  · rintro ⟨z,hz,h⟩
    rw [drops_zero.mp hz]
    exact h
  · exact fun h => ⟨a,drops_start _,h⟩

theorem succ (k m a : M) : Accept (S k) m a ↔ ∃ x, Accept k m (pair x a) := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨x,_,_,_,_,hd⟩ := drops_pair.mp hz
    exact ⟨x,z,hd,h⟩
  · rintro ⟨x,z,hd,h⟩
    have hp : le (pair x a) z := lt_succ.mp hd.2.1
    have hk := lt_of_lt_of_le (lt_add_of_pos_right k (pair_pos x a)) (drops_budget hd)
    exact ⟨z,drops_step hk (lt_of_lt_of_le (fst_lt_pair x a) hp)
      (lt_of_lt_of_le (snd_lt_pair x a) hp) hp hd,h⟩

private theorem payload (e : Fin n → M) (b a z : A.Tm n) :
    Inst.test e (A.payloadG b a z) ↔ ∃ k m, tv e b = pair k m ∧
      Drops (tv e z) k (tv e a) ∧ Holds m (tv e z) := by
  have bd {j : Nat} (ρ : Fin j → M) (p q : A.Tm j) :
      Inst.test ρ (A.truthBdG p q) ↔ Holds (tv ρ p) (tv ρ q) := sat_truthBdG ..
  simp only [A.payloadG, Inst.test_ex, Inst.test_conj, Inst.test_eq, Inst.test_toFm,
    bv_drop, bd, tv_pair, tv_wk, tv_var]
  rfl

theorem unpack (e : Fin n → M) (b a z : Term n) :
    sat e (A.Outer.payload b a z) ↔ ∃ k m, val e b = pair k m ∧
      Drops (val e z) k (val e a) ∧ Holds m (val e z) := by
  rw [A.Outer.payload, A.Outer.tri, sat_sub, ← Inst.test, payload]
  rfl

theorem truth (e : Fin n → M) (k m a : Term n) :
    sat e (A.Outer.truth (A.Outer.consT k m) a) ↔ Accept (val e k) (val e m) (val e a) := by
  rw [A.Outer.truth, sat_ex, Accept]
  apply exists_congr
  intro z
  rw [unpack, val_lift, val_lift]
  change (∃ i j, pair (val e k) (val e m) = pair i j ∧
    Drops z i (val e a) ∧ Holds j z) ↔ _
  constructor
  · rintro ⟨i,j,h,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj h
    exact r
  · exact fun r => ⟨_,_,rfl,r⟩

theorem first (m a : Term n) :
    Proof Γ (.iff (A.Outer.truth (A.Outer.consT (.num 0) m) a) (A.Outer.bdTruth m a)) := by
  apply consequence
  intro N _ _ ρ _
  rw [sat_iff, truth, sat_bdTruth]
  exact zero _ _

theorem step (k m a : Term n) :
    Proof Γ (.iff (A.Outer.truth (A.Outer.consT (.add k (.num 1)) m) a)
      (.ex (A.Outer.truth (A.Outer.consT k.lift m.lift) (A.Outer.consT (.var 0) a.lift)))) := by
  apply consequence
  intro N _ _ ρ _
  rw [sat_iff, truth, sat_ex]
  apply (succ (val ρ k) (val ρ m) (val ρ a)).trans
  apply exists_congr
  intro x
  rw [truth, val_lift, val_lift]
  change Accept _ _ _ ↔ Accept (val ρ k) (val ρ m) (pair x (val (ext x ρ) a.lift))
  rw [val_lift]

end LTF.I.Translate.PrefixPA
