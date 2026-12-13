import LTF.A.Reflection

/-!
# From a uniform graph theorem to the generator premise

All variables below are arithmetic object variables. The proof constructor
has input k and output d. The instance graph binds the closed arithmetic
code q to the literal template and [k]. The translator receives the closed
code q. The verifier checks d against its output u.
Nothing here supplies a graph, translation, or verification theorem.
-/
namespace LTF.A.Outer
open Laver.Arith (Term Form Proof PA Context empty push raiseCtx ltSentence)

variable {n : Nat} {Γ : Context n}

/-- Slots of the four-variable body, starting with the innermost,
are u (translation), q (closed formula), d (proof), k (input). -/
def runBody (B : Backend) (i : Nat) : Form 4 :=
  .and (instanceGraph (.num i) (single (.var 3)) (.var 1))
    (.and (bin B.translate (.var 1) (.var 0))
          (bin B.prfTE (.var 2) (.var 0)))

def generatorBody (B : Backend) := runBody B sigmaBlock.code

/-- Slot 0 of graph is the input, slot 1 the output. -/
def GraphRun (B : Backend) (graph : Form 2) : Form 0 :=
  .all (.ex (.ex (.ex
    (.and (bin graph (.var 3) (.var 2)) (generatorBody B)))))

def GraphTotal (graph : Form 2) : Form 0 :=
  .all (.ex (bin graph (.var 1) (.var 0)))

def GraphCorrect (B : Backend) (graph : Form 2) : Form 0 :=
  .all (.all (.imp (bin graph (.var 1) (.var 0))
    (checked B fixed (single (.var 1)) (.var 0))))

private theorem runBody_spec (B : Backend) (i : Nat) (ρ : Env 4) :
    (runBody B i).eval ρ ↔ (formSigma1 i (Code.length (Code.cons (ρ 3) 0)) = true ∧
      substCode i (Code.cons (ρ 3) 0) = ρ 1) ∧
      denotes B.translate (ρ 1) (ρ 0) ∧
      denotes B.prfTE (ρ 2) (ρ 0) := by
  simp only [runBody, Form.eval_and, instance_spec, bin_eval, single,
    consT_eval, Term.eval]

/-- Standard-model specification, used only to check the wiring of the
four slots. No semantic premise is used in any derivation below. -/
theorem graphRun_spec (B : Backend) (graph : Form 2) :
    (GraphRun B graph).eval empty ↔ ∀ k, ∃ d q u, denotes graph k d ∧
      (formSigma1 sigmaBlock.code (Code.length (Code.cons k 0)) = true ∧
        substCode sigmaBlock.code (Code.cons k 0) = q) ∧
      denotes B.translate q u ∧
      denotes B.prfTE d u := by
  simp only [GraphRun, generatorBody, Form.eval_ex, Form.eval_and, Form.eval,
    runBody_spec, bin_eval, Term.eval]
  rfl

namespace Generator

/-- Eliminate the witness, then put that very eigenvariable back at the
head of an existential with a new body. -/
theorem map {p q : Form (n+1)} (e : Proof Γ (.ex p))
    (k : Proof (p :: raiseCtx Γ) q) : Proof Γ (.ex q) := by
  apply Proof.exE e
  apply Proof.exI (.var 0)
  rw [open_up]
  exact k

theorem retain {p : Form n} {q : Form (n+2)}
    (hp : Proof Γ p) (e : Proof Γ (.ex (.ex q))) :
    Proof Γ (.ex (.ex (.and p.lift.lift q))) := by
  apply map e
  apply map (Proof.here (.ex q) (raiseCtx Γ))
  exact .pair ((wk ((wk hp).more (.ex q))).more _) (.here _ _)

theorem retain_bin (graph : Form 2) :
    (bin graph (.var (1 : Fin 2)) (.var 0)).lift.lift =
      bin graph (.var 3) (.var 2) := by
  rw [Form.lift, Form.lift, bin_sub, bin_sub]
  rfl

/-- The same d works for every occurrence of the graph and verifier. -/
theorem combine (B : Backend) (graph : Form 2)
    {Δ : Context 1}
    (total : Proof Δ (.ex (bin graph (.var 1) (.var 0))))
    (correct : Proof Δ (.all (.imp (bin graph (.var 1) (.var 0))
      (checked B fixed (single (.var 1)) (.var 0))))) :
    Proof Δ (.ex (.ex (.ex (.and (bin graph (.var 3) (.var 2)) (generatorBody B))))) := by
  apply map total
  have g := Proof.here (bin graph (.var 1) (.var 0)) (raiseCtx Δ)
  have checks := Proof.mp (correct.fresh.more _) g
  rw [← retain_bin]
  exact retain g checks

/-- Forget the extra conjunct only after opening all three witnesses. -/
theorem forget (B : Backend) (graph : Form 2) {Δ : Context 1}
    (h : Proof Δ (.ex (.ex (.ex (.and (bin graph (.var 3) (.var 2)) (generatorBody B)))))) :
    Proof Δ (.ex (checked B fixed (single (.var 1)) (.var 0))) := by
  change Proof Δ (.ex (.ex (.ex (generatorBody B))))
  apply map h
  apply map (Proof.here _ _)
  apply map (Proof.here _ _)
  exact .snd (.here _ _)

end Generator

theorem graph_run_imp (B : Backend) (graph : Form 2) :
    PA (.imp (GraphTotal graph) (.imp (GraphCorrect B graph) (GraphRun B graph))) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  exact Generator.combine B graph
    ((Proof.here (GraphTotal graph) []).more _).fresh
    (Proof.here (GraphCorrect B graph) _).fresh

theorem generated_imp (B : Backend) (graph : Form 2) :
    PA (.imp (GraphRun B graph) (Generated B)) :=
  .intro (.gen (Generator.forget B graph (Proof.here (GraphRun B graph) []).fresh))

theorem graph_run (B : Backend) (graph : Form 2)
    (total : PA (GraphTotal graph)) (correct : PA (GraphCorrect B graph)) :
    PA (GraphRun B graph) :=
  .mp (.mp (graph_run_imp B graph) total) correct

theorem generated_of_graph (B : Backend) (graph : Form 2)
    (run : PA (GraphRun B graph)) : PA (Generated B) :=
  .mp (generated_imp B graph) run

theorem generated_of_total_correct (B : Backend) (graph : Form 2)
    (total : PA (GraphTotal graph)) (correct : PA (GraphCorrect B graph)) :
    PA (Generated B) :=
  generated_of_graph B graph (graph_run B graph total correct)

theorem upper_graph (B : Backend) (graph : Form 2)
    (run : PA (GraphRun B graph)) (eqn : PA TruthEquation) :
    PA (.imp (RFN B) ltSentence) :=
  upper B (generated_of_graph B graph run) eqn

theorem upper_total_correct (B : Backend) (graph : Form 2)
    (total : PA (GraphTotal graph)) (correct : PA (GraphCorrect B graph))
    (eqn : PA TruthEquation) : PA (.imp (RFN B) ltSentence) :=
  upper_graph B graph (graph_run B graph total correct) eqn

end LTF.A.Outer
