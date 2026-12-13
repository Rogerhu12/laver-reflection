import LTF.A.TruthBd

/-!
# Arithmetical partial truth for arbitrary existential prefixes

The witness is a complete valuation z. Its suffix after the block of
witnesses must equal the original assignment a, and the rest is precisely
the environment needed for the bounded matrix. No bound on the number of
witnesses or on the length of a is imposed. Truth is proved correct on
well-formed codes in the standard natural numbers.
-/

namespace LTF.A
variable {n k : Nat}

theorem Env.code_prepend (x : Nat) (η : Env n) :
    (Env.code (n:=n+1) (fun i => Fin.cases x η i)) = Code.cons x η.code := by
  let θ : Env (n+1) := Fin.cases x η
  change θ.code = _
  apply Code.ext
  · simp
  · intro i hi
    rw [Env.length_code] at hi
    rw [Env.get_code θ ⟨i,hi⟩]
    cases i with
    | zero => rw [Code.get_cons_zero]; rfl
    | succ j =>
      rw [Code.get_cons_succ, Env.get_code η ⟨j,Nat.lt_of_succ_lt_succ hi⟩]
      rfl

theorem Env.code_append_succ (u : Env (k+1)) (η : Env n) :
    (u.append η).code =
      Code.cons (u 0) ((Env.append (k:=k) (fun i => u i.succ) η).code) :=
  Env.code_prepend _ _

/-- Dropping k entries is equivalent to factoring the assignment as
a k-slot prefix and the specified suffix. The length check is needed when
the suffix is empty. -/
theorem Env.prefix_iff (k a z : Nat) :
    (k ≤ Code.length z ∧ Code.drop z k = a) ↔
      ∃ u : Env k, (u.append (readEnv a)).code = z := by
  induction k generalizing z with
  | zero =>
    constructor
    · rintro ⟨_,he⟩
      rw [Code.drop_zero] at he
      exact ⟨Fin.elim0,(code_readEnv a).trans he.symm⟩
    · rintro ⟨u,he⟩
      change (readEnv a).code = z at he
      rw [code_readEnv] at he
      exact ⟨Nat.zero_le _,(Code.drop_zero z).trans he.symm⟩
  | succ k ih =>
    constructor
    · rintro ⟨hl,hd⟩
      have hn : z ≠ 0 := by
        intro h
        rw [h, Code.length_zero] at hl
        omega
      rw [← Code.cons_head_tail hn, Code.length_cons] at hl
      rw [← Code.cons_head_tail hn, Code.drop_cons_succ] at hd
      obtain ⟨v,hv⟩ := (ih (Code.tail z)).mp ⟨Nat.le_of_succ_le_succ hl,hd⟩
      refine ⟨fun i => Fin.cases (motive:=fun _ => Nat) (Code.head z) v i, ?_⟩
      rw [Env.code_append_succ]
      change Code.cons (Code.head z) (v.append (readEnv a)).code = z
      rw [hv, Code.cons_head_tail hn]
    · rintro ⟨u,rfl⟩
      rw [Env.code_append_succ, Code.length_cons, Code.drop_cons_succ]
      obtain ⟨hl,hd⟩ := (ih _).mpr ⟨fun i => u i.succ, rfl⟩
      exact ⟨Nat.succ_le_succ hl,hd⟩

theorem BEval.trueAt_assignment (m : Nat) (η : Env n) :
    BEval.TrueAt m η.code ↔ ∃ p : Bd n, p.code = m ∧ p.eval η := by
  generalize he : η.code = z
  have hl : Code.length z = n := he ▸ Env.length_code η
  subst n
  have hr : readEnv z = η := by
    funext i
    change Code.get z i.val = _
    exact (congrArg (fun a => Code.get a i.val) he.symm).trans (η.get_code i)
  unfold BEval.TrueAt
  rw [hr]

/-- The complete assignment, including witnesses, is z. -/
def payloadG (b a z : Tm n) : Fm n :=
  .ex (.ex (.conj (.eq b.wk.wk (.pair (.var 1) (.var 0)))
    (.conj (dropG z.wk.wk (.var 1) a.wk.wk).toFm (truthBdG (.var 0) z.wk.wk))))

def truthG (b a : Tm n) : Fm n := .ex (payloadG b.wk a.wk (.var 0))

theorem payloadG_spec (ρ : Env n) (b a z : Tm n) :
    (payloadG b a z).eval ρ ↔
      ∃ p : Block (Code.length (a.eval ρ)), p.code = b.eval ρ ∧
        ∃ u : Env p.arity, (u.append (readEnv (a.eval ρ))).code = z.eval ρ ∧
          p.body.eval (u.append (readEnv (a.eval ρ))) := by
  simp only [payloadG, Fm.eval, Tm.eval_pair, Tm.eval_wk, Tm.eval, Bd.eval_toFm,
    dropG_spec, truthBdG_trueAt, Env.prefix_iff]
  change (∃ t m, b.eval ρ = Code.cons t m ∧
      (∃ u : Env t, (u.append (readEnv (a.eval ρ))).code = z.eval ρ) ∧
        BEval.TrueAt m (z.eval ρ)) ↔ _
  constructor
  · rintro ⟨t,m,hb,⟨u,hu⟩,hm⟩
    rw [← hu, BEval.trueAt_assignment] at hm
    obtain ⟨p,rfl,hp⟩ := hm
    exact ⟨⟨t,p⟩,hb.symm,u,hu,hp⟩
  · rintro ⟨⟨t,p⟩,hp,u,hu,he⟩
    refine ⟨t,p.code,hp.symm,⟨u,hu⟩,?_⟩
    rw [← hu, BEval.trueAt_assignment]
    exact ⟨p,rfl,he⟩

private def Payload (b a z : Nat) : Prop :=
  ∃ p : Block (Code.length a), p.code = b ∧
    ∃ u : Env p.arity, (u.append (readEnv a)).code = z ∧ p.body.eval (u.append (readEnv a))

private theorem eval_payload (ρ : Env n) (b a z : Tm n) :
    (payloadG b a z).eval ρ ↔ Payload (b.eval ρ) (a.eval ρ) (z.eval ρ) :=
  payloadG_spec ρ b a z

/-- The truth formula itself rejects off-domain inputs in the standard model.
The explicit formation test still belongs to the reflection antecedent. -/
theorem truthG_spec_all (ρ : Env n) (b a : Tm n) :
    (truthG b a).eval ρ ↔ trSigma1 (b.eval ρ) (a.eval ρ) := by
  simp only [truthG, Fm.eval, eval_payload, Tm.eval_wk, Tm.eval]
  constructor
  · rintro ⟨_,p,hp,u,_,he⟩
    exact ⟨p,hp,u,he⟩
  · rintro ⟨p,hp,u,he⟩
    exact ⟨(u.append (readEnv (a.eval ρ))).code,p,hp,u,rfl,he⟩

theorem truthG_spec (ρ : Env n) (b a : Tm n)
    (_h : formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true) :
    (truthG b a).eval ρ ↔ trSigma1 (b.eval ρ) (a.eval ρ) :=
  truthG_spec_all ρ b a

end LTF.A
