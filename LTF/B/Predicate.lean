import LTF.B.Compute
import LTF.B.Fixed
import LTF.B.Splice

/-!
# The binary proof predicate

The three certificate formats are the direct row scan, a derivation using
fixed schematic Hilbert rules, and a splice of three checked derivations.
Every format checks the *same* tape number. The direct scan gives completeness.
Neither the formula nor its rule list depends on the input ZF proof.
-/
namespace LTF.B
open Laver.Arith Internal Internal.Replay Raw
variable {n m : Nat} {Γ : Context n}

def prfAt (d q : Term n) : Form n :=
  unionF ((verify embedding).graph (pairT d q) (.num 1))
    (unionF (accepts fixedRules d q) (splice fixedRules d q))

/-- Public order of slots is proof, conclusion. -/
def prfTE : Form 2 := prfAt (.var 0) (.var 1)

theorem sub_prfAt (s : Sub n m) (d q : Term n) :
    (prfAt d q).sub s = prfAt (d.sub s) (q.sub s) := by
  simp only [prfAt,sub_unionF,A.sub_graph,sub_pairT,sub_accepts,sub_splice]
  rfl

theorem prfTE_sub (s : Sub 2 n) :
    prfTE.sub s = prfAt (s 0) (s 1) := sub_prfAt s _ _

theorem prfAt_eval (ρ : Env n) (d q : Term n) :
    (prfAt d q).eval ρ ↔ Prf_TE (d.eval ρ) (q.eval ρ) = true := by
  rw [prfAt,unionF_eval,unionF_eval,(verify embedding).spec,eval_pairT,
    Term.eval,eq_comm (a := 1),verify_iff]
  exact ⟨fun h => h.elim id (fun g =>
    g.elim (fixed_sound ρ d q) (splice_sound fixed_valid ρ d q)), Or.inl⟩

theorem prfTE_spec (ρ : Env 2) :
    prfTE.eval ρ ↔ Prf_TE (ρ 0) (ρ 1) = true :=
  prfAt_eval ρ (.var 0) (.var 1)

theorem prfTE_iff (d q : Nat) :
    prfTE.eval (push d (push q empty)) ↔ Prf_TE d q = true :=
  prfTE_spec _

theorem prfTE_code (p : Tape) (a : Fm) :
    prfTE.eval (push (tapeCode p) (push a.code empty)) ↔ check TE p a = true := by
  rw [prfTE_iff,Prf_TE,Prf_code]

theorem prfTE_row (l : Line) (p : Tape) (q : Nat) :
    prfTE.eval (push (cons l.code (tapeCode p)) (push q empty)) ↔
      scan TE p = true ∧ l.ok TE p = true ∧ q = l.out.code := by
  rw [prfTE_iff,← tapeCode_cons,Prf_TE,Prf_iff]
  constructor
  · rintro ⟨r,a,he,rfl,h⟩
    have er := (readTape_eq_some_iff.mpr he).symm.trans (readTape_code _)
    cases Option.some.inj er
    obtain ⟨h,g⟩ := check_iff.mp h
    obtain ⟨hp,hl⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨hp,hl,congrArg Fm.code (Option.some.inj g).symm⟩
  · rintro ⟨hp,hl,rfl⟩
    exact ⟨_,_,rfl,rfl,check_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hp,hl⟩,rfl⟩⟩

/-- An arbitrary index is allowed. Its certificate must reconstruct
exactly the displayed formula and that formula must be the requested goal. -/
theorem prfTE_scheme (m : Nat) (a : Fm) (q : Nat) :
    prfTE.eval (push (tapeCode (single (.scheme m) a)) (push q empty)) ↔
      a = instanceAt embedding m ∧ q = a.code := by
  rw [single, tapeCode_cons, prfTE_row]
  simp only [scan,Line.ok,Origin.read,TE,decide_eq_true_eq,Option.some.injEq,true_and,
    eq_comm (a := instanceAt embedding m)]

theorem prfTE_two (k : Nat) :
    prfTE.eval (push (tapeCode (onlyAxiom embedding k))
      (push (pack 0 (pack 1 (pack 0 (nm k 0) (succAt 0 1)) (succAt 1 0))
        embedding.body).code empty)) :=
  (prfTE_code _ _).mpr (scheme_two embedding k)

/-- Closed computation as an actual PA proof, for each checked ground pair. -/
theorem prf_num {d q : Nat} (h : Prf_TE d q = true) :
    Proof Γ (prfAt (.num d) (.num q)) :=
  unionL (scan_num h)

def schemeGoal (a : Term n) := packT 0 a (.num embedding.body.code)
def schemeTape (m a : Term n) := (singleT (nodeT 8 [m]) (schemeGoal a)).tape

private theorem scheme_eval (e : Unary) (ρ : Env n) (m a : Term n)
    (ha : a.eval ρ = (nm (m.eval ρ) 0).code) :
    (singleT (nodeT 8 [m]) (packT 0 a (.num e.body.code))).tape.eval ρ =
        tapeCode (single (.scheme (m.eval ρ)) (instanceAt e (m.eval ρ))) ∧
      (packT 0 a (.num e.body.code)).eval ρ = (instanceAt e (m.eval ρ)).code := by
  have hh : (packT 0 a (.num e.body.code)).eval ρ = (instanceAt e (m.eval ρ)).code := by
    simp only [eval_packT,ha,instanceAt,pack_code,Term.eval]
  exact ⟨(codes_singleT (O := .scheme (m.eval ρ)) (o := nodeT 8 [m])
    (by rw [eval_nodeT]; rfl) hh).1,hh⟩

theorem scheme_terms (ρ : Env n) (m a b : Term n)
    (h : (Horn.prov fixedRules (ticket m a b)).eval ρ) :
    (schemeTape m a).eval ρ =
        tapeCode (single (.scheme (m.eval ρ)) (instanceAt embedding (m.eval ρ))) ∧
      (schemeGoal a).eval ρ = (instanceAt embedding (m.eval ρ)).code := by
  have hv := Horn.prov_sound (auth_zero TE) fixed_valid ρ _ h
  rw [eval_ticket, auth_ticket] at hv
  exact scheme_eval embedding ρ m a hv.1

theorem scheme_intro (m a b : Term n) (h : Proof Γ (Horn.prov fixedRules (ticket m a b))) :
    Proof Γ (prfAt (schemeTape m a) (schemeGoal a)) :=
  unionR (unionL (direct_accept m a b h))

/-- Both existential variables are numeral graphs for the same index.
The proof number in the last conjunct is a term, including the annotation. -/
def schemeChecks : Form 0 :=
  .all (.ex (.ex (.and (Horn.prov fixedRules (ticket (.var 2) (.var 1) (.var 0)))
    (prfAt (schemeTape (.var 2) (.var 1)) (schemeGoal (.var 1))))))

theorem scheme_PA : PA schemeChecks := by
  let R : OutRel := {
    atO := fun m a b => .and (Horn.prov fixedRules (ticket m a b))
      (prfAt (schemeTape m a) (schemeGoal a))
    subst := by
      intro n m s i a b
      simp only [Form.and,Form.sub,Horn.sub_prov,sub_ticket,sub_prfAt]
      rfl }
  change PA R.total
  apply Proof.gen
  refine ticketRel.elimO (.var 0) _ ?_ (Proof.fresh ticket_total)
  rw [Form.lift,Form.lift,OutRel.sub_someO,OutRel.sub_someO]
  exact R.introO (.var 2) (.var 1) (.var 0)
    (.pair (.here _ _) (scheme_intro (.var 2) (.var 1) (.var 0) (.here _ _)))

end LTF.B
