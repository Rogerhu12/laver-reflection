import LTF.B.Predicate

/-!
# A single derivation for the output of the generator

The only external input is a tape and its ZF check, packaged in UpperInput.
The proof predicate itself is fixed before that input is selected.
-/
namespace LTF.B
open Laver.Arith Internal Internal.Replay
variable {n : Nat} {Γ : Context n}

def verification : OutRel where
  atO _ r q := prfAt r q
  subst s _ r q := sub_prfAt s r q

namespace Internal
open X

private def blank : Registers 0 :=
  ⟨fun _ => .num 0,fun _ => .lit [] (.eq 0 0)⟩

theorem rigid_expr (a : X) (ha : a.rigid = true) (r : Registers n) :
    expr r a = (expr blank a).sub (m := n) Fin.elim0 := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg _ ih | all _ _ ih =>
    simp only [expr,sub_nodeT,List.map_cons,List.map_nil,Term.sub,ih ha]
  | imp _ _ ih jh =>
    rw [rigid,Bool.and_eq_true] at ha
    simp only [expr,sub_nodeT,List.map_cons,List.map_nil,ih ha.1,jh ha.2]

theorem rigid_eval (a : X) (ha : a.rigid = true) :
    (expr blank a).eval empty = (a.eval 0).code := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg _ ih | all _ _ ih =>
    simp only [expr,eval_nodeT,List.map_cons,List.map_nil,Term.eval,eval,Fm.code,ih ha]
  | imp _ _ ih jh =>
    rw [rigid,Bool.and_eq_true] at ha
    simp only [expr,eval_nodeT,List.map_cons,List.map_nil,eval,Fm.code,ih ha.1,jh ha.2]

theorem rigid_pa (a : X) (ha : a.rigid = true) (v : Vec 9 n) :
    Proof Γ (.eq ((expr Circuit.regs a).sub v) (.num (a.eval 0).code)) := by
  rw [expr_sub,rigid_expr a ha,← rigid_eval a ha]
  exact Raw.ground_eq _ _

theorem fixed_check (p : Tape) (a : X) (ha : a.rigid = true) (v : Vec 9 n)
    (h : check .zf p (a.eval 0) = true) :
    Proof Γ (Raw.checked ((emit Circuit.regs (.const p)).sub v)
      ((expr Circuit.regs a).sub v)) := by
  let b := (refAt p 0).getD (.eq 0 0)
  have eq := Order.flipEq (rigid_pa (Γ := Γ) a ha v)
  have hp := Proof.replace (Raw.checked (RecT.lit p b) (.var 0)) eq
  simp only [Form.inst,Raw.sub_checked,RecT.sub_lit] at hp
  exact hp (Raw.checked_num p _ b (lift_check embedding h))

theorem check_successor (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(safe fixedRules).atV i v]
      (prfAt ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v)) := by
  have hp := fixed_left i v
  have hv := fixed_right i v
  let prem := X.all 0 (upperBody embedding sigmaHat)
  have hu := fixed_check (Γ := [(safe fixedRules).atV i v]) c.tape prem rfl v c.correct
  let r := (emit Circuit.regs (condBlock embedding sigmaHat).plan).sub v
  let u := (emit Circuit.regs (.const c.tape)).sub v
  let w := (Circuit.schemeT embedding).sub v
  let a := (expr Circuit.regs prem).sub v
  let b := (expr Circuit.regs (two embedding)).sub v
  let q := (expr Circuit.regs (goal sigmaHat)).sub v
  change Proof _ (prfAt (mpT (mpT r u a (nodeT 3 [b,q])) w b q).tape q)
  exact Raw.unionR (Raw.unionR (splice_intro r u w a b q hp hu hv))

end Internal

/-- The formula is ∀k ∃d ∃q (Output(k,d,q) ∧ PrfTE(d,q)).
The two witnesses occur identically in the graph and checker. -/
def generated (c : UpperInput) : Form 0 :=
  .all (.ex (.ex (.and (outputGraph c (.var 2) (.var 1) (.var 0))
    (prfAt (.var 1) (.var 0)))))

theorem generator_PA (c : UpperInput) : PA (generated c) :=
  output_transport c (safe fixedRules) verification fixed_total
    (prf_num (generator_nat c 0)) fixed_reach (check_successor c)

/-- Binary application in the consumer's variable order. -/
def applyPrf (d q : Term n) := prfTE.sub (fun i => Fin.cases d (fun _ => q) i)

theorem applyPrf_eq (d q : Term n) : applyPrf d q = prfAt d q :=
  prfTE_sub _

theorem generated_binary (c : UpperInput) :
    PA (.all (.ex (.ex (.and (outputGraph c (.var 2) (.var 1) (.var 0))
      (applyPrf (.var 1) (.var 0)))))) := by
  rw [applyPrf_eq]
  exact generator_PA c

private theorem verify_slots (k r q : Nat) :
    (verification.atO (n := 3) (.var 2) (.var 1) (.var 0)).eval
      (push q (push r (push k empty))) ↔ Prf_TE r q = true :=
  prfAt_eval (push q (push r (push k empty))) (.var 1) (.var 0)

theorem generated_eval (c : UpperInput) :
    (generated c).eval empty ↔ ∀ k, Prf_TE (d c k) (sigmaCode k) = true := by
  apply (verification.certified_eval c).trans
  exact forall_congr' fun k => verify_slots k (d c k) (sigmaCode k)

/-- Metatheoretic primitive recursiveness and single use of the scheme
are separate from the Peano derivation. -/
theorem uniform (c : UpperInput) : BasicPR (d c) ∧
    (∀ k, uses (generate c k) = [k+2]) ∧ PA (generated c) :=
  ⟨(concrete_numeric c).1,generate_uses c,generator_PA c⟩

end LTF.B
