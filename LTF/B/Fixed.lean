import LTF.B.Certified

/-!
# A rule catalogue independent of the fixed ZF proof

The final library is compiled with the upper statement as the antecedent
of an implication. The ground zero-input proof and the given ZF proof
are both absent. The direct scheme rule checks the two numeral graphs
for its own index. Each use produces a single axiom record.
-/
namespace LTF.B.Internal.Replay
open Laver.Arith X
variable {n : Nat}

/-- Produce the scheme line only from a simultaneous numeral certificate. -/
def direct (e : Unary) : Clause :=
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  ⟨3, ticket (.var 0) (.var 1) (.var 2), .num 0,
    verified (singleT (nodeT 8 [.var 0]) a) a⟩

private theorem direct_valid (e : Unary) (ρ : Env 3)
    (h : auth (.te e) ((ticket (.var 0) (.var 1) (.var 2)).eval ρ)) :
    auth (.te e) ((direct e).head.eval ρ) := by
  have hn := (auth_ticket (.te e) (ρ 0) (ρ 1) (ρ 2)).mp h
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  have ha : a.eval ρ = (instanceAt e (ρ 0)).code := by
    simp only [a, eval_packT, Term.eval, hn.1, instanceAt, pack_code]
  have ho : (nodeT 8 [.var 0]).eval ρ = (Origin.scheme (ρ 0)).code := rfl
  exact auth_of_codes (codes_singleT ho ha) ha
    (single_correct (o := .scheme (ρ 0)) (t := .te e) rfl)

theorem direct_sound (e : Unary) : Horn.Sound (auth (.te e)) (direct e) :=
  fun ρ h _ => direct_valid e ρ h

def fixedRules : List Clause :=
  direct embedding :: seedNum :: stepNum :: startClause 0 :: startClause 1 ::
    extra embedding :: modus :: (updateRules 0 (by decide) ++
      (updateRules 1 (by decide) ++
        library (condBlock embedding sigmaHat).plan (imp (all 0 (upperBody embedding sigmaHat))
          (imp (two embedding) (goal sigmaHat)))))

theorem fixed_valid : Valid embedding fixedRules := by
  intro r h
  simp only [fixedRules, List.mem_cons, List.mem_append] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact direct_sound _
  · exact seedNum_sound _
  · exact stepNum_sound _
  · exact start_sound _ _ (by decide)
  · exact start_sound _ _ (by decide)
  · exact extra_sound _
  · exact modus_sound (auth_fields _)
  · exact library_sound embedding (stepBlock 0 (by decide)).typed _ h
  · exact library_sound embedding (stepBlock 1 (by decide)).typed _ h
  · exact library_sound embedding (condBlock embedding sigmaHat).typed _ h

theorem fixed_init :
    PA ((safe fixedRules).atV (.num 0) (Trace.first machine)) := by
  refine .pair (Trace.seed machine) (.pair ?_ (.pair ?_ ?_))
  · rw [initial_numbers]
    exact seedNum_rule (.tail _ (.head _))
  · exact start_rule (.tail _ (.tail _ (.tail _ (.head _))))
  · exact start_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem fixed_advance (i : Term n) (v : Vec 9 n) :
    Proof [(safe fixedRules).atV i v]
      ((safe fixedRules).atV (next i) (Trace.step machine v)) := by
  let h := Proof.here (live fixedRules i v) []
  refine .pair ((Proof.intro (Trace.advance machine i v)).closed.mp h.fst)
    (.pair ?_ (.pair ?_ ?_))
  · have nt := stepNum_rule (cs := fixedRules) (.tail _ (.tail _ (.head _)))
      (v 0) (v 1) (v 2) h.snd.fst
    have e : numbers.sub Circuit.step =
        ticket (next (.var 0)) (Circuit.num 0) (Circuit.num 1) := rfl
    change Proof _ (Horn.prov _ (numbers.sub (seqS Circuit.step v)))
    rw [← seqTerm, e]
    exact nt
  · refine nextProof i v h 0 (by decide) ?_
    intro r hr
    simp only [fixedRules, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hr)))))))
  · refine nextProof i v h 1 (by decide) ?_
    intro r hr
    simp only [fixedRules, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hr))))))))

theorem fixed_total : PA (safe fixedRules).total :=
  invariant machine _ fixed_init fixed_advance

theorem fixed_reach (i : Term n) (v : Vec 9 n) :
    Proof [(safe fixedRules).atV i v] (Trace.reach machine i v) :=
  .fst (.here _ _)

theorem fixed_left (i : Term n) (v : Vec 9 n) :
    Proof [(safe fixedRules).atV i v]
      (Horn.prov fixedRules ((read (condBlock embedding sigmaHat).plan
        (imp (all 0 (upperBody embedding sigmaHat)) (imp (two embedding) (goal sigmaHat)))).sub v)) := by
  let h := Proof.here (live fixedRules i v) []
  refine replay (condBlock embedding sigmaHat).typed v h.snd.fst (oldProof i v h) ?_
  intro r hr
  simp only [fixedRules, List.mem_cons, List.mem_append]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))))

theorem fixed_right (i : Term n) (v : Vec 9 n) :
    Proof [(safe fixedRules).atV i v] (Horn.prov fixedRules
      (verified ((Circuit.schemeT embedding).sub v)
        ((expr Circuit.regs (two embedding)).sub v))) := by
  have h := Proof.here (live fixedRules i v) []
  exact apply_extra embedding (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    v h.snd.fst

theorem fixed_modus : modus ∈ fixedRules :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem fixed_sound (ρ : Env n) (d q : Term n) :
    (accepts fixedRules d q).eval ρ → Prf_TE (d.eval ρ) (q.eval ρ) = true :=
  accepts_sound (t := TE) fixed_valid ρ d q

theorem direct_accept (m a b : Term n) {Γ : Context n}
    (h : Proof Γ (Horn.prov fixedRules (ticket m a b))) :
    Proof Γ (accepts fixedRules
      (singleT (nodeT 8 [m]) (packT 0 a (.num embedding.body.code))).tape
      (packT 0 a (.num embedding.body.code))) := by
  have hd : direct embedding ∈ fixedRules := .head _
  exact accepts_intro _ _ (Horn.fire hd (extend m (extend a (extend b Fin.elim0)))
    h (Horn.zero _))

def ticketRel : OutRel where
  atO m a b := Horn.prov fixedRules (ticket m a b)
  subst s m a b := by rw [Horn.sub_prov, sub_ticket]

/-- Induction in PA constructs the two numeral graphs simultaneously. -/
theorem ticket_total : PA (.all (.ex (.ex
    (Horn.prov fixedRules (ticket (.var 2) (.var 1) (.var 0)))))) := by
  let f := ticketRel.someO (n := 1) (.var 0)
  change PA (.all f)
  refine .mp (.mp (.base (.induction f)) ?_) (.gen (.intro ?_))
  · unfold f
    rw [Form.inst, OutRel.sub_someO]
    exact ticketRel.introO (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
      (seedNum_rule (.tail _ (.head _)))
  · unfold f
    rw [OutRel.sub_someO]
    refine ticketRel.elimO (.var 0) _ ?_ (.here _ _)
    rw [Form.lift, Form.lift, OutRel.sub_someO, OutRel.sub_someO]
    exact ticketRel.introO (next (.var 2))
      (packT 1 (.var 0) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code))
      (stepNum_rule (.tail _ (.tail _ (.head _))) (.var 2) (.var 1) (.var 0) (.here _ _))

end LTF.B.Internal.Replay
