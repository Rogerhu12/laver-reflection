import LTF.A.Reflection
import LTF.B.Output

/-!
The generator gives one proof and one conclusion in a shared state.
Use that conclusion as the witness in both halves of the check.
The auxiliary arithmetic sentence code enters one binder later.
-/
namespace LTF.I
open Laver.Arith
open A.Outer

/-- C supplies a single finite pure-ZF derivation. -/
def FixedProof : Prop := Nonempty B.UpperInput

/-- A proves the equation for the symbolic argument. -/
def SymbolicTruth : Prop := PA TruthEquation

/-- The scope is (q,d,k), numbered from zero. -/
def emitted (c : B.UpperInput) : Form 3 :=
  B.Internal.outputGraph c (.var 2) (.var 1) (.var 0)

/-- B checks the generated tape with its own conclusion. -/
def VerifyOutput (v : Form 2) : Prop :=
  ∀ c : B.UpperInput, Proof [emitted c] (bin v (.var 1) (.var 0))

/-- A constructs the closed-instance code at the open singleton parameter. -/
def SubstituteFixed : Prop :=
  PA (.all (.ex (instanceGraph fixed (single (.var 1)) (.var 0))))

/-- B must match the output conclusion with a translation of the
arithmetic code computed by A. The new scope here is (r,q,d,k). -/
def TranslateOutput (t : Form 2) : Prop :=
  ∀ c : B.UpperInput, Proof
    [instanceGraph fixed (single (.var 3)) (.var 0), (emitted c).lift]
    (bin t (.var 0) (.var 1))

namespace Upper
variable {n m : Nat} {Γ : Context n} (K : Backend)

private def withCode (b a d r : Term n) : Form n :=
  .ex (.and (instanceGraph b.lift a.lift r.lift)
    (.and (bin K.translate r.lift (.var 0)) (bin K.prfTE d.lift (.var 0))))

private theorem withCode_sub (b a d r : Term n) (s : Laver.Arith.Sub n m) :
    (withCode K b a d r).sub s =
      withCode K (b.sub s) (a.sub s) (d.sub s) (r.sub s) := by
  simp only [withCode, Form.ex, Form.and, Form.sub, instance_sub, bin_sub, lift_sub]
  rfl

theorem check (b a d r q : Term n)
    (hi : Proof Γ (instanceGraph b a r))
    (ht : Proof Γ (bin K.translate r q))
    (hv : Proof Γ (bin K.prfTE d q)) :
    Proof Γ (checked K b a d) := by
  change Proof Γ (.ex (withCode K b.lift a.lift d.lift (.var 0)))
  apply Proof.exI r
  rw [Form.inst, withCode_sub, lift_plug, lift_plug, lift_plug]
  change Proof Γ (withCode K b a d r)
  apply Proof.exI q
  simp only [Form.inst, Form.and, Form.sub, instance_sub, bin_sub, lift_plug]
  exact .pair hi (.pair ht hv)

private def closedCode (k : Term n) : Form n :=
  .ex (instanceGraph fixed (single k.lift) (.var 0))

private theorem closedCode_sub (k : Term n) (s : Laver.Arith.Sub n m) :
    (closedCode k).sub s = closedCode (k.sub s) := by
  simp only [closedCode, Form.ex, Form.sub, instance_sub, single, consT_sub, lift_sub]
  rfl

theorem matchOutput (c : B.UpperInput) (s : SubstituteFixed)
    (v : VerifyOutput K.prfTE) (t : TranslateOutput K.translate) :
    Proof [emitted c] (checked K fixed (single (.var 2)) (.var 1)) := by
  have one : Proof [] (closedCode (n := 1) (.var 0)) := Proof.fresh s
  have three := proof_sub one (m := 3) (fun _ => .var 2)
  rw [closedCode_sub] at three
  have give : Proof [emitted c]
      (.ex (instanceGraph fixed (single (.var 3)) (.var 0))) := three.closed
  apply Proof.exE give
  rw [Form.lift, checked_sub]
  have h := wk (v c)
  rw [Form.lift, bin_sub] at h
  exact check K _ _ _ (.var 0) (.var 1) (.here _ _) (t c) (h.more _)

private def someTape (b a : Term n) : Form n :=
  .ex (checked K b.lift a.lift (.var 0))

private theorem someTape_sub (b a : Term n) (s : Laver.Arith.Sub n m) :
    (someTape K b a).sub s = someTape K (b.sub s) (a.sub s) := by
  simp only [someTape, Form.ex, Form.sub, checked_sub, lift_sub]
  rfl

private theorem giveTape (b a d : Term n) (h : Proof Γ (checked K b a d)) :
    Proof Γ (someTape K b a) := by
  apply Proof.exI d
  rw [Form.inst, checked_sub, lift_plug, lift_plug]
  exact h

/-- Derive A's exact universally quantified generation statement in PA.
Only the two local sequents mention the generator's output graph. -/
theorem generated (c : B.UpperInput) (s : SubstituteFixed)
    (v : VerifyOutput K.prfTE) (t : TranslateOutput K.translate) : PA (Generated K) := by
  apply Proof.gen
  change Proof [] (someTape K fixed (single (.var 0)))
  have pairs := (B.Internal.output_total c).fresh
  refine Proof.exE pairs (Proof.exE (.here _ _) ?_)
  rw [Form.lift, Form.lift, someTape_sub, someTape_sub]
  exact giveTape K _ _ (.var 1) ((matchOutput K c s v t).weak (by simp; exact .inl rfl))

end Upper

theorem upper (K : Backend) (c : FixedProof) (a : SymbolicTruth)
    (s : SubstituteFixed) (v : VerifyOutput K.prfTE) (t : TranslateOutput K.translate) :
    PA (.imp (RFN K) ltSentence) := by
  obtain ⟨d⟩ := c
  exact A.Outer.upper K (Upper.generated K d s v t) a

namespace SigmaGraph
open B.Internal
variable {n m : Nat}

private def result : Term 9 := expr Circuit.regs (B.X.goal B.sigmaHat)

private theorem result_eval (k : Nat) :
    result.eval (Circuit.state k) = B.sigmaCode (k+1) := by
  rw [result, expr_eval (Circuit.regs_codes k), B.X.eval_goal]
  rfl

def zero (k q : Term n) : Form n :=
  .and (.eq k (.num 0)) (.eq q (.num (B.sigmaCode 0)))

def state (j q : Term n) (v : Vec 9 n) : Form n :=
  .and (Trace.reach machine j v) (.eq q (result.sub v))

def succ (k q j : Term n) : Form n :=
  .and (.eq k (next j)) (bind true n 9 (state (upN 9 j) (upN 9 q) (slots n 9)))

/-- Projection onto the output conclusion. The fixed circuit state needs
no input ZF tape. Its conclusion term depends on the numeral registers. -/
def graph (k q : Term n) : Form n :=
  .imp (.neg (zero k q)) (.ex (succ k.lift q.lift (.var 0)))

private theorem sub_state (σ : Laver.Arith.Sub n m) (j q : Term n) (v : Vec 9 n) :
    (state j q v).sub σ = state (j.sub σ) (q.sub σ) (VSub σ v) := by
  simp only [state, Form.and, Form.sub, Trace.sub_reach, seqTerm]
  rfl

private theorem sub_succ (σ : Laver.Arith.Sub n m) (k q j : Term n) :
    (succ k q j).sub σ = succ (k.sub σ) (q.sub σ) (j.sub σ) := by
  simp only [succ, Form.and, Form.sub, next, Term.sub, bind_sub, sub_state,
    upper_sub, slot_sub]

theorem sub_graph (σ : Laver.Arith.Sub n m) (k q : Term n) :
    (graph k q).sub σ = graph (k.sub σ) (q.sub σ) := by
  simp only [graph, Form.ex, Form.sub, zero, Form.and, sub_succ, up_term]
  rfl

private theorem projectEx {p q : Form (n+1)} (f : Proof [p] q) :
    Proof [.ex p] (.ex q) := by
  apply Proof.negI (q := .all (.neg p))
  · apply Proof.gen
    apply Proof.negI (q := q)
    · exact f.weak (fun x h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    · exact (Proof.fresh (Proof.here (.all (.neg q)) [.ex p])).more _
  · exact (Proof.here (.ex p) []).more _

private theorem projectBlock (w : Nat) {p q : Form (n+w)} (f : Proof [p] q) :
    Proof [bind true n w p] (bind true n w q) := by
  induction w with
  | zero => exact f
  | succ w ih => exact ih (projectEx f)

private theorem projectOr {p q r s : Form n} (f : Proof [p] q) (g : Proof [r] s) :
    Proof [.imp (.neg p) r] (.imp (.neg q) s) := by
  apply Proof.intro
  apply (Proof.intro g).closed.mp
  apply ((Proof.here (.imp (.neg p) r) []).more (.neg q)).mp
  exact Proof.negI (f.weak (fun x h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))
    ((Proof.here (.neg q) _).more _)

private theorem projectSucc (c : B.UpperInput) (k d q j : Term n) :
    Proof [Output.atSucc c k d q j] (succ k q j) := by
  have h := Proof.here (Output.atSucc c k d q j) []
  refine .pair h.fst ?_
  let a := Output.atState c (upN 9 j) (upN 9 d) (upN 9 q) (slots n 9)
  let b := state (upN 9 j) (upN 9 q) (slots n 9)
  have ha := Proof.here a []
  have f : Proof [a] b := .pair ha.fst ha.snd.snd
  exact (Proof.intro (projectBlock (n := n) 9 f)).closed.mp h.snd

theorem project (c : B.UpperInput) (k d q : Term n) :
    Proof [outputGraph c k d q] (graph k q) := by
  apply projectOr
  · have h := Proof.here (Output.atZero c k d q) []
    exact .pair h.fst h.snd.snd
  · exact projectEx (projectSucc c _ _ _ _)

private theorem succ_eval (ρ : Env n) (k q j : Term n) :
    (succ k q j).eval ρ ↔ k.eval ρ = j.eval ρ + 1 ∧
      q.eval ρ = B.sigmaCode (j.eval ρ + 1) := by
  rw [succ, Form.eval_and, eval_bind_ex]
  refine and_congr_right fun _ => ?_
  simp only [state, Form.eval_and, Trace.reach_eval, eval_upN, Form.eval,
    Term.eval_sub, eval_slots]
  have hs (v : Env 9) :
      (fun i => (slots n 9 i).eval (pushV ρ 9 v)) = v := eval_slots ρ v
  simp only [hs, machine_run]
  constructor
  · rintro ⟨v, rfl, h⟩
    rw [result_eval] at h
    exact h
  · intro h
    exact ⟨_, rfl, h.trans (result_eval _).symm⟩

private theorem split_index (f : Nat → Nat) (k q : Nat) :
    (¬ (k = 0 ∧ q = f 0) → ∃ j, k = j+1 ∧ q = f (j+1)) ↔ q = f k := by
  cases k <;> simp

private theorem eval_pair (ρ : Env n) (k q : Term n) (a : Nat) :
    (Form.and (.eq k (.num 0)) (.eq q (.num a))).eval ρ ↔
      k.eval ρ = 0 ∧ q.eval ρ = a := by
  rw [Form.eval_and]
  rfl

private theorem zero_eval (ρ : Env n) (k q : Term n) :
    (zero k q).eval ρ ↔ k.eval ρ = 0 ∧ q.eval ρ = B.sigmaCode 0 :=
  eval_pair ρ k q _

theorem graph_eval (ρ : Env n) (k q : Term n) :
    (graph k q).eval ρ ↔ q.eval ρ = B.sigmaCode (k.eval ρ) := by
  rw [graph, Form.eval, Form.eval, Form.eval_ex]
  rw [zero_eval]
  simp only [succ_eval, Term.eval_lift]
  exact split_index B.sigmaCode _ _

end SigmaGraph

namespace Translation
variable {n m : Nat}

def recognized (r : Term n) : Form n :=
  .ex (instanceGraph fixed (single (.var 0)) r.lift)

def special (r q : Term n) : Form n :=
  .ex (.and (instanceGraph fixed (single (.var 0)) r.lift)
    (SigmaGraph.graph (.var 0) q.lift))

def select (ordinary : Form 2) (r q : Term n) : Form n :=
  .imp (.neg (special r q)) (.and (.neg (recognized r)) (bin ordinary r q))

theorem sub_select (ordinary : Form 2) (r q : Term n) (σ : Laver.Arith.Sub n m) :
    (select ordinary r q).sub σ = select ordinary (r.sub σ) (q.sub σ) := by
  simp only [select, special, recognized, Form.ex, Form.and, Form.sub, bin_sub,
    instance_sub, SigmaGraph.sub_graph, A.Outer.lift_sub]
  rfl

theorem atIndex {Γ : Context n} (ordinary : Form 2) (k r q : Term n)
    (i : Proof Γ (instanceGraph fixed (single k) r))
    (g : Proof Γ (SigmaGraph.graph k q)) :
    Proof Γ (select ordinary r q) := by
  apply B.Internal.Output.left
  apply Proof.exI k
  simp only [Form.inst, Form.and, Form.sub, instance_sub, SigmaGraph.sub_graph, lift_plug]
  exact .pair i g

end Translation

/-- On a closed instance of the fixed period block, target B's packed
numeral instance. All other inputs use the ordinary translation. -/
def translation (ordinary : Form 2) : Form 2 :=
  Translation.select ordinary (.var 0) (.var 1)

theorem translateOutput (ordinary : Form 2) : TranslateOutput (translation ordinary) := by
  intro c
  rw [bin, translation, Translation.sub_select]
  have h := wk (SigmaGraph.project c (n := 3) (.var 2) (.var 1) (.var 0))
  rw [Form.lift, SigmaGraph.sub_graph] at h
  exact Translation.atIndex ordinary (.var 3) _ _ (.here _ _) (h.more _)

/-- External checks of the two translation branches. -/
def FixedInstance (k r : Nat) : Prop :=
  (A.sigmaBlock.close (fun _ => k)).code = r

private theorem instance_eval {n : Nat} (ρ : Env n) (p : A.Block 1) (k r : Term n) :
    (instanceGraph (.num p.code) (single k) r).eval ρ ↔
      (p.close (fun _ => k.eval ρ)).code = r.eval ρ := by
  rw [instance_spec, single, consT_eval]
  change A.formSigma1 p.code (A.Code.length (A.Code.cons (k.eval ρ) 0)) = true ∧
    A.substCode p.code (A.Code.cons (k.eval ρ) 0) = r.eval ρ ↔ _
  rw [← A.Env.code_singleton, A.Env.length_code, A.formSigma1_code, A.substCode_code]
  exact ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

theorem fixedInstance_eval {n : Nat} (ρ : Env n) (k r : Term n) :
    (instanceGraph fixed (single k) r).eval ρ ↔ FixedInstance (k.eval ρ) (r.eval ρ) :=
  instance_eval ρ A.sigmaBlock k r

/-- The rightmost bounded universal in the period matrix has bound 2^k.
Its two innermost slots have already been reserved for the existential
witnesses, so the exponent remaining after closure is a closed numeral. -/
private def readIndex {n : Nat} : A.Bd n → Nat
  | .conj _ (.conj _ (.conj _ (.conj _ (.all (.pow _ t) _)))) =>
    t.eval (fun _ => 0)
  | _ => 0

private theorem recover (k : Nat) :
    readIndex (A.sigmaBlock.close (fun _ => k)).body = k := by
  change (A.Tm.num k : A.Tm 0).wk.wk.eval (fun _ => 0) = k
  simp only [A.Tm.wk, A.Tm.eval_ren, A.Tm.eval_num]

theorem fixedInstance_unique {k j r : Nat} (a : FixedInstance k r) (b : FixedInstance j r) :
    k = j := by
  unfold FixedInstance at a b
  have e := A.Block.code_injective (a.trans b.symm)
  exact (recover k).symm.trans ((congrArg (fun p : A.Block 0 => readIndex p.body) e).trans
    (recover j))

theorem translation_eval (ordinary : Form 2) (r q : Nat) :
    denotes (translation ordinary) r q ↔
      (∃ k, FixedInstance k r ∧ q = B.sigmaCode k) ∨
      ((¬ ∃ k, FixedInstance k r) ∧ denotes ordinary r q) := by
  rw [denotes, translation, Translation.select, Form.eval, Form.eval, Form.eval_and,
    Form.eval, bin_eval, Translation.special, Translation.recognized, Form.eval_ex, Form.eval_ex]
  simp only [Form.eval_and, fixedInstance_eval, SigmaGraph.graph_eval, Term.eval_lift]
  exact (not_imp_comm_or _ _)
where
  not_imp_comm_or (p q : Prop) : (¬ p → q) ↔ p ∨ q := by
    constructor
    · intro h
      by_cases hp : p
      · exact .inl hp
      · exact .inr (h hp)
    · exact fun h k => h.elim (fun hp => False.elim (k hp)) id

theorem translation_fixed (ordinary : Form 2) {k r : Nat} (h : FixedInstance k r) (q : Nat) :
    denotes (translation ordinary) r q ↔ q = B.sigmaCode k := by
  rw [translation_eval]
  constructor
  · rintro (⟨j, hj, he⟩ | ⟨hno, _⟩)
    · rw [fixedInstance_unique h hj]
      exact he
    · exact False.elim (hno ⟨k, h⟩)
  · intro e
    exact .inl ⟨k, h, e⟩

theorem translation_other (ordinary : Form 2) {r : Nat}
    (h : ¬ ∃ k, FixedInstance k r) (q : Nat) :
    denotes (translation ordinary) r q ↔ denotes ordinary r q := by
  rw [translation_eval]
  constructor
  · rintro (⟨k, hk, _⟩ | ⟨_, p⟩)
    · exact False.elim (h ⟨k,hk⟩)
    · exact p
  · exact fun p => .inr ⟨h,p⟩

end LTF.I
