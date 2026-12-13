import LTF.A.Outer

/-!
# Elementary order reasoning inside PA

All judgments below are derivations in the shared natural deduction calculus.
The split at a successor uses induction to prove that every nonzero witness
has a predecessor, then eliminates the predecessor existential with a fresh
variable. The order symbol enters only via its defining axiom.
-/
namespace LTF.A.Outer
open Laver.Arith
variable {n : Nat} {Γ : Context n} {s t u : Term n} {r : Form n}

namespace Order

theorem symm (h : Proof Γ (.eq s t)) : Proof Γ (.eq t s) := by
  have e := Proof.replace (.eq (.var 0) s.lift) h
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e
  exact e (.refl _)

theorem trans (h : Proof Γ (.eq s t)) (k : Proof Γ (.eq t u)) : Proof Γ (.eq s u) := by
  have e := Proof.replace (.eq s.lift (.var 0)) k
  simp only [Form.inst, Form.sub, Term.sub, lift_plug, Sub.plug, Fin.cases_zero] at e
  exact e h

theorem congrS (h : Proof Γ (.eq s t)) : Proof Γ (.eq (next s) (next t)) := by
  have e := Proof.replace (.eq (next s).lift (next (.var 0))) h
  simp only [Form.inst, Form.sub, lift_plug, next, Term.sub, Sub.plug, Fin.cases_zero] at e
  exact e (.refl _)

theorem congrAdd (x : Term n) (h : Proof Γ (.eq s t)) :
    Proof Γ (.eq (.add x s) (.add x t)) := by
  have e := Proof.replace (.eq (Term.add x s).lift (.add x.lift (.var 0))) h
  simp only [Form.inst, Form.sub, lift_plug, Term.sub, Sub.plug, Fin.cases_zero] at e
  exact e (.refl _)

theorem liftEq (h : Proof Γ (.eq s t)) : Proof (raiseCtx Γ) (.eq s.lift t.lift) := by
  simpa only [Form.lift, Form.sub, term_shift] using wk h

theorem liftLt (h : Proof Γ (.lt s t)) : Proof (raiseCtx Γ) (.lt s.lift t.lift) := by
  simpa only [Form.lift, Form.sub, term_shift] using wk h

theorem absurd {p : Form n} (h : Proof Γ p) (k : Proof Γ (.neg p)) : Proof Γ r :=
  .reductio (h.more _) (k.more _)

theorem ltI (z : Term n) (h : Proof Γ (.eq t (.add s (next z)))) : Proof Γ (.lt s t) := by
  apply Proof.mp (.snd (.base (.ldef s t)))
  apply Proof.exI z
  simpa only [Form.inst, Form.sub, lift_plug, Term.sub, next, Sub.plug, Fin.cases_zero] using h

theorem ltE (h : Proof Γ (.lt s t))
    (k : Proof (.eq t.lift (.add s.lift (next (.var 0))) :: raiseCtx Γ) r.lift) :
    Proof Γ r :=
  .exE (.mp (.fst (.base (.ldef s t))) h) k

theorem zeroAdd (x : Term n) : Proof Γ (.eq (.add (.num 0) x) x) := by
  let p : Form (n+1) := .eq (.add (.num 0) (.var 0)) (.var 0)
  have b : Proof Γ (p.inst (.num 0)) := .base (.add0 (.num 0))
  have st : Proof Γ (.all (.imp p (p.sub (succSub n)))) := by
    apply Proof.gen
    apply Proof.intro
    have h := Proof.here p (raiseCtx Γ)
    exact trans (.base (.addS (.num 0) (.var 0))) (congrS h)
  exact Proof.spec (.mp (.mp (.base (.induction p)) b) st) x

def pred (x : Term n) : Form n :=
  .imp (.neg (.eq x (.num 0))) (.ex (.eq x.lift (next (.var 0))))

theorem hasPred (x : Term n) : Proof Γ (pred x) := by
  let p : Form (n+1) := pred (.var 0)
  have b : Proof Γ (p.inst (.num 0)) := by
    apply Proof.intro
    exact absurd (.refl (.num 0)) (.here _ _)
  have st : Proof Γ (.all (.imp p (p.sub (succSub n)))) := by
    apply Proof.gen
    apply Proof.intro
    apply Proof.intro
    exact Proof.exI (.var 0) (.refl (next (.var 0)))
  have e := Proof.spec (.mp (.mp (.base (.induction p)) b) st) x
  exact e

theorem casesPred (x : Term n)
    (a : Proof (.eq x (.num 0) :: Γ) r)
    (b : Proof (.eq x.lift (next (.var 0)) :: raiseCtx Γ) r.lift) : Proof Γ r := by
  let p := Form.eq x (.num 0)
  let q : Form n := .ex (.eq x.lift (next (.var 0)))
  have nq : Proof Γ (.imp q r) := .intro (.exE (.here _ _) (by
    apply Proof.weak b
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))
  have nr := Proof.here (.neg r) Γ
  have np : Proof (.neg r :: Γ) (.neg p) := .negI
    (.mp (((Proof.intro a).more _).more _) (.here _ _)) (nr.more _)
  exact .reductio (.mp (nq.more _) (.mp ((hasPred x).more _) np)) nr

end Order

theorem ltZ (t : Term n) : Proof Γ (.neg (.lt t (.num 0))) := by
  apply Proof.negI (q := .eq (next (.num 0)) (.num 0)) _ (.base (.nz _))
  apply Order.ltE (Proof.here _ Γ)
  let e := Form.eq (.num 0) (.add t.lift (next (.var 0)))
  have h := Proof.here e (raiseCtx (.lt t (.num 0) :: Γ))
  exact Order.absurd (Order.symm (Order.trans h (.base (.addS _ _)))) (.base (.nz _))

theorem ltSelf (t : Term n) : Proof Γ (.lt t (next t)) :=
  Order.ltI (.num 0)
    (Order.symm (Order.trans (.base (.addS _ _)) (Order.congrS (.base (.add0 _)))))

theorem ltStep (h : Proof Γ (.lt s t)) : Proof Γ (.lt s (next t)) := by
  apply Order.ltE h
  simp only [Form.lift, Form.sub, next, term_shift]
  have he := Proof.here (Form.eq t.lift (.add s.lift (next (.var 0)))) (raiseCtx Γ)
  exact Order.ltI (next (.var 0))
    (Order.trans (Order.congrS he) (Order.symm (.base (.addS _ _))))

theorem ltSplit (h : Proof Γ (.lt s (next t)))
    (a : Proof (.lt s t :: Γ) r)
    (b : Proof (.eq s t :: Γ) r) : Proof Γ r := by
  apply Order.ltE h
  let x : Term (n+1) := .var 0
  let e := Form.eq (next t.lift) (.add s.lift (next x))
  let Δ := e :: raiseCtx Γ
  have he : Proof Δ (.eq t.lift (.add s.lift x)) :=
    .mp (.base (.inj _ _)) (Order.trans (.here _ _) (.base (.addS _ _)))
  have hlt : Proof Δ (.imp (.lt s.lift t.lift) r.lift) := by
    simpa only [Form.lift, Form.sub, term_shift] using (wk (Proof.intro a)).more e
  have heq : Proof Δ (.imp (.eq s.lift t.lift) r.lift) := by
    simpa only [Form.lift, Form.sub, term_shift] using (wk (Proof.intro b)).more e
  apply Order.casesPred x
  · exact .mp (heq.more _)
      (Order.symm (Order.trans (he.more _)
        (Order.trans (Order.congrAdd _ (.here _ _)) (.base (.add0 _)))))
  · have hlt' : Proof (raiseCtx Δ) (.imp (.lt s.lift.lift t.lift.lift) r.lift.lift) := by
      simpa only [Form.lift, Form.sub, term_shift] using wk hlt
    have he' := Order.liftEq he
    exact .mp (hlt'.more _)
      (Order.ltI (.var 0) (Order.trans (he'.more _) (Order.congrAdd _ (.here _ _))))

theorem zeroLtSucc (t : Term n) : Proof Γ (.lt (.num 0) (next t)) :=
  Order.ltI t (Order.symm (Order.zeroAdd _))

end LTF.A.Outer
