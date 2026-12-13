import LTF.A.Reflection

/-! The trial predicate T(l,x,s) includes existence of the records at
level s, both eligible cells, and admission of x. The assignment z includes
the prefix of witnesses, not the dummy argument x. The bound on entries
does not bound z. Slot 0 of a predicate is its first argument. -/
namespace LTF.A.Outer
open Laver.Arith (Term Form Proof PA Context empty push sigma ltSentence)

variable {n m : Nat} {Γ : Context n}

def prefixBoundG (b z s : Tm n) : Bd n :=
  .ex b (.ex b.wk
    (.conj (.eq b.wk.wk (.pair (.var 1) (.var 0)))
      (.all (.var 1) (.ex s.wk.wk.wk
        (getG z.wk.wk.wk.wk (.var 1) (.var 0))))))

def prefixBound (b z s : Term n) :=
  tri (prefixBoundG (.var 0) (.var 1) (.var 2)).out.toForm b z s

theorem prefixBound_spec (ρ : Env n) (b z s : Term n) :
    (prefixBound b z s).eval ρ ↔ ∃ t m, b.eval ρ = Code.cons t m ∧
      ∀ i, i < t → i < Code.length (z.eval ρ) ∧ Code.get (z.eval ρ) i < s.eval ρ := by
  rw [prefixBound,tri,Form.eval_sub,Laver.Arith.BForm.toForm_correct,Bd.eval_out]
  simp only [prefixBoundG,Bd.eval,Tm.eval_wk,Tm.eval_pair,getG_spec,Tm.eval]
  change (∃ t, t < b.eval ρ ∧ ∃ m, m < b.eval ρ ∧ b.eval ρ = Code.cons t m ∧
    ∀ i, i < t → ∃ x, x < s.eval ρ ∧ i < Code.length (z.eval ρ) ∧ Code.get (z.eval ρ) i = x) ↔ _
  constructor
  · rintro ⟨t,_,m,_,e,h⟩
    refine ⟨t,m,e,fun i hi => ?_⟩
    obtain ⟨x,hx,hl,he⟩ := h i hi
    exact ⟨hl,he ▸ hx⟩
  · rintro ⟨t,m,e,h⟩
    refine ⟨t,e.symm ▸ Code.fst_lt_cons _ _,m,e.symm ▸ Code.snd_lt_cons _ _,e,fun i hi => ?_⟩
    exact ⟨_,(h i hi).2,(h i hi).1,rfl⟩

def output (b a s : Term n) :=
  Form.ex (.and (payload b.lift a.lift (.var 0)) (prefixBound b.lift (.var 0) s.lift))

theorem output_sub (b a s : Term n) (τ : Args n m) :
    (output b a s).sub τ = output (b.sub τ) (a.sub τ) (s.sub τ) := by
  simp only [output,prefixBound,Form.ex,Form.and,Form.sub,payload_sub,tri_sub,lift_sub]
  rfl

theorem output_truth {b a s : Term n} (h : Proof Γ (output b a s)) :
    Proof Γ (truth b a) := by
  apply Proof.exE h
  rw [Form.lift,truth_sub,term_shift,term_shift]
  exact payload_intro (z := .var 0) (.fst (.here _ _))

/-- D must prove this for all internal positive lengths. -/
def Trials (T : Form 3) : Form 0 :=
  .imp ltSentence (.all (.imp (.lt (.num 0) (.var 0))
    (.ex (tri T (.var 1) (.num 0) (.var 0)))))

/-- The unused universal argument is bound after the length is selected.
It affects trial admission only, leaving all old assignment slots intact. -/
def usable (T : Form 3) (b a l : Term n) : Form n :=
  .all (.all (.imp (tri T l.lift.lift (.var 1) (.var 0))
                     (output b.lift.lift a.lift.lift (.var 0))))

/-- The finite witness interface, before any appeal to LT. The conversion
of an accepted proof to the unused-input case belongs in this interface. -/
def Recovery (B : Backend) (T : Form 3) : Form 0 :=
  .all (.all (.all (.imp (accepted B (.var 2) (.var 1) (.var 0))
    (.ex (.and (.lt (.num 0) (.var 0)) (usable T (.var 3) (.var 2) (.var 0)))))))

theorem useZero {T : Form 3} {b a l : Term n}
    (h : Proof Γ (usable T b a l))
    (d : Proof Γ (.ex (tri T l.lift (.num 0) (.var 0)))) :
    Proof Γ (truth b a) := by
  have g : Proof Γ (.all (.imp (tri T l.lift (.num 0) (.var 0))
    (output b.lift a.lift (.var 0)))) := by
    have g := h.spec (.num 0)
    simp only [Form.inst,Form.sub,tri_sub,output_sub,lift_sub,lift_plug] at g
    exact g
  apply Proof.exE d
  rw [Form.lift,truth_sub,term_shift,term_shift]
  exact output_truth ((g.fresh.more _).mp (.here _ _))

theorem lower (B : Backend) (T : Form 3) (d : PA (Trials T)) (recov : PA (Recovery B T)) :
    PA (.imp ltSentence (RFN B)) := by
  have trial1 := (Proof.mp d.closed (Proof.here ltSentence [])).fresh
  have trial4 : Proof [ltSentence.lift.lift.lift.lift]
      (.imp (.lt (.num 0) (.var 0)) (.ex (tri T (.var 1) (.num 0) (.var 0)))) := by
    have h := proof_sub trial1 (m := 4) (fun _ => .var 0)
    have eq : ltSentence.lift.sub (m := 4) (fun _ => .var 0) =
        ltSentence.lift.lift.lift.lift := by
      simp only [Form.lift,form_comp]
      congr 1
      funext i
      exact Fin.elim0 i
    change Proof [ltSentence.lift.sub (m := 4) (fun _ => .var 0)] _ at h
    rw [eq] at h
    simp only [Form.sub,Form.ex,tri_sub] at h
    exact h
  apply Proof.intro
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  have plan := recov.fresh.fresh.fresh
  have need := plan.closed.mp (Proof.here (accepted B (.var 2) (.var 1) (.var 0))
    [ltSentence.lift.lift.lift])
  apply Proof.exE need
  change Proof _ ((truth (.var (2 : Fin 3)) (.var 1)).sub (Laver.Arith.Sub.shift 3))
  rw [truth_sub,term_shift,term_shift]
  exact useZero (T := T) (l := .var 0) (.snd (.here _ _))
    (((trial4.more _).more _).mp (.fst (.here _ _)))

theorem assemble (B : Backend) (T : Form 3)
    (gen : PA (Generated B)) (eqn : PA TruthEquation)
    (d : PA (Trials T)) (recov : PA (Recovery B T)) : PA (goal B) :=
  .pair (lower B T d recov) (upper B gen eqn)

end LTF.A.Outer
