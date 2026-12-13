import LTF.B.Uniform

/-!
# A separate graph for the translated numeral instance

This graph depends on the input number and the fixed matrix. It does not
read a generator trace, a proof code or a ZF proof. The PA invariant
identifies the circuit counter with the bound variable, so that the
same conclusion satisfies this graph and the binary proof predicate.
-/
namespace LTF.B
open Laver.Arith Internal Internal.Replay
variable {n m : Nat} {Γ : Context n}

namespace Target

def matrix (e : Unary) (k q a b : Term n) : Form n :=
  .and (Horn.prov fixedRules (ticket k a b)) (.eq q (packT 0 a (.num e.body.code)))

def bindB (e : Unary) (k q a : Term n) : Form n :=
  .ex (matrix e k.lift q.lift a.lift (.var 0))

def graph (e : Unary) (k q : Term n) : Form n :=
  .ex (bindB e k.lift q.lift (.var 0))

theorem sub_matrix (e : Unary) (s : Sub n m) (k q a b : Term n) :
    (matrix e k q a b).sub s =
      matrix e (k.sub s) (q.sub s) (a.sub s) (b.sub s) := by
  simp only [matrix, Form.and, Form.sub, Horn.sub_prov, sub_ticket, sub_packT, Term.sub]

theorem sub_bindB (e : Unary) (s : Sub n m) (k q a : Term n) :
    (bindB e k q a).sub s = bindB e (k.sub s) (q.sub s) (a.sub s) := by
  simp only [bindB, Form.ex, Form.sub, sub_matrix, up_term]
  rfl

theorem sub_graph (e : Unary) (s : Sub n m) (k q : Term n) :
    (graph e k q).sub s = graph e (k.sub s) (q.sub s) := by
  simp only [graph, Form.ex, Form.sub, sub_bindB, up_term]
  rfl

theorem introduce (e : Unary) (k q a b : Term n)
    (h : Proof Γ (Horn.prov fixedRules (ticket k a b)))
    (eq : Proof Γ (.eq q (packT 0 a (.num e.body.code)))) :
    Proof Γ (graph e k q) := by
  refine Proof.exI a ?_
  rw [Form.inst, sub_bindB, plug_term, plug_term]
  change Proof Γ (bindB e k q a)
  refine Proof.exI b ?_
  rw [Form.inst, sub_matrix, plug_term, plug_term, plug_term]
  exact .pair h eq

private theorem ground_pack (a b : Nat) :
    PA (.eq (.num (packCode 0 a b)) (packT 0 (.num a) (.num b))) :=
  Order.flipEq (Raw.ground_eq (packT 0 (.num a) (.num b)) (ids 0))

theorem zero (e : Unary) : PA (graph e (.num 0) (.num (instanceAt e 0).code)) := by
  refine introduce e _ _ (.num (nm 0 0).code) (.num (nm 0 1).code)
    (seedNum_rule (.tail _ (.head _))) ?_
  rw [instanceAt, pack_code]
  exact ground_pack _ _

/-- The only use here of soundness of PA is to read the already established
totality theorem in the standard model. -/
theorem tickets (k : Nat) : ∃ a b : Nat, Horn.Derivation fixedRules (node 1 [k,a,b]) := by
  have h := ticket_total.sound empty (fun _ h => False.elim (List.not_mem_nil h))
  rw [Form.eval] at h
  have g := h k
  simp only [Form.eval_ex, Horn.prov_iff_derivation, eval_ticket] at g
  exact g

theorem ticket_read {k a b : Nat} (h : Horn.Derivation fixedRules (node 1 [k,a,b])) :
    a = (nm k 0).code ∧ b = (nm k 1).code := by
  have hs : ∀ {x}, Horn.Derivation fixedRules x → auth TE x := by
    intro x hx
    induction hx with
    | zero => exact auth_zero TE
    | applyRule hc σ _ _ hl hr => exact fixed_valid _ hc σ hl hr
  exact (auth_ticket TE _ _ _).mp (hs h)

theorem graph_eval (e : Unary) (ρ : Env n) (k q : Term n) :
    (graph e k q).eval ρ ↔ q.eval ρ = (instanceAt e (k.eval ρ)).code := by
  simp only [graph, bindB, matrix, Form.eval_ex, Form.eval_and, Form.eval,
    Horn.prov_iff_derivation, eval_ticket, eval_packT, Term.eval_lift, Term.eval]
  change (∃ a b, Horn.Derivation fixedRules (node 1 [k.eval ρ,a,b]) ∧
    q.eval ρ = packCode 0 a e.body.code) ↔ _
  rw [instanceAt, pack_code]
  constructor
  · rintro ⟨a,b,h,eq⟩
    rw [← (ticket_read h).1]
    exact eq
  · intro eq
    obtain ⟨a,b,h⟩ := tickets (k.eval ρ)
    exact ⟨a,b,h,by rw [(ticket_read h).1]; exact eq⟩

/-- In addition to the proof invariant, slot 0 records the time index. -/
def synced : Rel 9 where
  atV i v := .and ((safe fixedRules).atV i v) (.eq (v 0) i)
  subst s i v := by
    simp only [Form.and, Form.sub, (safe fixedRules).subst]

theorem start : PA (synced.atV (.num 0) (Trace.first machine)) :=
  .pair fixed_init (.refl _)

theorem step (i : Term n) (v : Vec 9 n) :
    Proof [synced.atV i v] (synced.atV (next i) (Trace.step machine v)) := by
  have h := Proof.here (synced.atV i v) []
  exact .pair ((Proof.intro (fixed_advance i v)).closed.mp h.fst) (Order.nextEq h.snd)

theorem total : PA synced.total := invariant machine synced start step

theorem reach (i : Term n) (v : Vec 9 n) :
    Proof [synced.atV i v] (Trace.reach machine i v) :=
  .fst (.fst (.here _ _))

theorem retime (i j a b : Term n) (eq : Proof Γ (.eq j i))
    (h : Proof Γ (Horn.prov fixedRules (ticket j a b))) :
    Proof Γ (Horn.prov fixedRules (ticket i a b)) := by
  have g := Proof.replace (Horn.prov fixedRules (ticket (.var 0) a.lift b.lift)) eq
  simp only [Form.inst, Horn.sub_prov, sub_ticket, plug_term] at g
  exact g h

theorem successor (e : Unary) (i : Term n) (v : Vec 9 n) :
    Proof [synced.atV i v]
      (graph e (next i) ((expr Circuit.regs (X.goal e)).sub v)) := by
  have h := Proof.here (synced.atV i v) []
  have prev := retime i (v 0) (v 1) (v 2) h.snd h.fst.snd.fst
  have now := stepNum_rule (cs := fixedRules) (.tail _ (.tail _ (.head _))) i (v 1) (v 2) prev
  exact introduce e _ _ _ _ now (.refl _)

end Target

/-- Shared numeral binding for the fixed translated arithmetic matrix. -/
def sigmaAt (k q : Term n) : Form n := Target.graph sigmaHat k q

theorem sub_sigmaAt (s : Sub n m) (k q : Term n) :
    (sigmaAt k q).sub s = sigmaAt (k.sub s) (q.sub s) :=
  Target.sub_graph sigmaHat s k q

theorem sigmaAt_eval (ρ : Env n) (k q : Term n) :
    (sigmaAt k q).eval ρ ↔ q.eval ρ = sigmaCode (k.eval ρ) :=
  Target.graph_eval sigmaHat ρ k q

def withTarget : OutRel where
  atO k r q := .and (sigmaAt k q) (prfAt r q)
  subst s k r q := by
    simp only [Form.and, Form.sub, sub_sigmaAt, sub_prfAt]

private theorem target_zero (c : UpperInput) :
    PA (withTarget.atO (.num 0) (.num (d c 0)) (.num (sigmaCode 0))) := by
  refine .pair ?_ (prf_num (generator_nat c 0))
  have hz := Target.zero sigmaHat
  rw [← translatePlug_sigma] at hz
  exact hz

private theorem target_successor (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [Target.synced.atV i v] (withTarget.atO (next i)
      ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v)) := by
  have h := Proof.here (Target.synced.atV i v) []
  exact .pair (Target.successor sigmaHat i v)
    ((Proof.intro (check_successor c i v)).closed.mp h.fst)

/-- The witness q is checked independently as the translation and as the
last formula of the proof d. These are object-language conjuncts. -/
theorem target_PA (c : UpperInput) : PA (withTarget.certified c) :=
  output_transport c Target.synced withTarget Target.total (target_zero c)
    Target.reach (target_successor c)

end LTF.B
