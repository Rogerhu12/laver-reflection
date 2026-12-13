import LTF.A.TruthPA

/-! The first binder removed is the *last* entry of the witness prefix.
This is why recursion peels the suffix after k drops. -/
namespace LTF.I.Translate
open A
variable {d : Nat}

def Prefix (k a : Nat) (ρ : A.Env d) : Prop :=
  ∃ z, (k ≤ Code.length z ∧ Code.drop z k = ρ.code) ∧ BEval.TrueAt a z

theorem Prefix.zero (t : A.Bd d) (ρ : A.Env d) :
    Prefix 0 t.code ρ ↔ t.eval ρ := by
  constructor
  · rintro ⟨z,⟨_,hz⟩,ht⟩
    rw [Code.drop_zero] at hz
    rw [hz, BEval.trueAt_assignment] at ht
    obtain ⟨s,hs,h⟩ := ht
    exact Bd.code_injective hs ▸ h
  · intro h
    exact ⟨ρ.code,⟨Nat.zero_le _, Code.drop_zero _⟩,
      (BEval.trueAt_assignment ..).mpr ⟨t,rfl,h⟩⟩

theorem Prefix.succ (k a : Nat) (ρ : A.Env d) :
    Prefix (k+1) a ρ ↔ ∃ x : Nat, Prefix (d := d+1) k a (Fin.cases x ρ) := by
  constructor
  · rintro ⟨z,⟨hl,hz⟩,ht⟩
    have hn : Code.drop z k ≠ 0 := by
      intro h
      have := (Code.drop_eq_zero z k).mp h
      omega
    rw [Code.drop_succ] at hz
    refine ⟨Code.head (Code.drop z k), z, ⟨by omega, ?_⟩, ht⟩
    rw [Env.code_prepend, ← hz, Code.cons_head_tail hn]
  · rintro ⟨x,z,⟨_,hz⟩,ht⟩
    rw [Env.code_prepend] at hz
    have hl := congrArg Code.length hz
    rw [Code.length_drop, Code.length_cons] at hl
    refine ⟨z,⟨by omega, ?_⟩,ht⟩
    rw [Code.drop_succ, hz, Code.tail_cons]

theorem Prefix.read (k a b : Nat) :
    Prefix k a (readEnv b) ↔ trSigma1 (Code.cons k a) b := by
  unfold Prefix
  rw [code_readEnv]
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨u,hu⟩ := (Env.prefix_iff k b z).mp hz
    rw [← hu, BEval.trueAt_assignment] at ht
    obtain ⟨p,hp,h⟩ := ht
    exact ⟨⟨k,p⟩,congrArg (Code.cons k) hp,u,h⟩
  · rintro ⟨⟨l,p⟩,he,u,h⟩
    change Code.cons l p.code = Code.cons k a at he
    obtain ⟨rfl,rfl⟩ := Code.cons_inj.mp he
    exact ⟨(u.append (readEnv b)).code, (Env.prefix_iff ..).mpr ⟨u,rfl⟩,
      (BEval.trueAt_assignment ..).mpr ⟨p,rfl,h⟩⟩

theorem Prefix.closed (k a : Nat) :
    Prefix (d := 0) k a Fin.elim0 ↔ trSigma1 (Code.cons k a) 0 := by
  have he : A.Env.code (n := 0) Fin.elim0 = 0 :=
    (Code.length_eq_zero _).mp (Env.length_code _)
  rw [← Prefix.read]
  simp only [Prefix, he, code_readEnv]

theorem tr_inst {b a : Nat} (h : formSigma1 b (Code.length a) = true) :
    trSigma1 (substCode b a) 0 ↔ trSigma1 b a :=
  (truthGround_iff _ _).symm.trans ((substGround h).symm.trans (truthGround_iff _ _))

end LTF.I.Translate
