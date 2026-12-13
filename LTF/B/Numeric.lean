import LTF.B.Generator
import LTF.B.PlanPR
import LTF.B.Basis

namespace LTF.B

namespace Counter

def state (n : Nat) := cons n
  (cons (tapeCode (registers n).even) (tapeCode (registers n).odd))

def applyStep (v : Nat) (h : v ≤ 1) (s : Nat) :=
  (stepBlock v h).plan.runCode (hd s) (hd (tl s)) (tl (tl s))

def tick (s : Nat) :=
  cons (hd s + 1) (cons (applyStep 0 (by decide) s) (applyStep 1 (by decide) s))

theorem tick_pr : PR tick :=
  PR.fst.succ.pair
    (((stepBlock 0 (by decide)).plan.runCode_pr .fst (.comp .fst .snd) (.comp .snd .snd)).pair
      ((stepBlock 1 (by decide)).plan.runCode_pr .fst (.comp .fst .snd) (.comp .snd .snd)))

theorem step (n : Nat) : tick (state n) = state (n+1) := by
  simp only [state, tick, applyStep, hd_cons, tl_cons, Plan.runCode_correct]
  rfl

theorem iterate (f s : Nat → Nat) (h : ∀ n, f (s n) = s (n+1)) (n : Nat) :
    iterN f (s 0) n = s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterN, ih, h]

theorem state_pr : PR state := (tick_pr.iter (state 0)).congr (iterate _ _ step)

theorem even_pr : PR (fun n => tapeCode (registers n).even) :=
  (PR.fst.comp (PR.snd.comp state_pr)).congr fun n => by rw [state,tl_cons,hd_cons]

theorem odd_pr : PR (fun n => tapeCode (registers n).odd) :=
  (PR.snd.comp (PR.snd.comp state_pr)).congr fun n => by rw [state,tl_cons,tl_cons]
end Counter

variable {e s : Unary}

theorem reduction_pr (c : CInput e s) : PR (fun k => tapeCode (reduction c k)) :=
  (endBlock c).plan.run_pr (r := registers) PR.id Counter.even_pr Counter.odd_pr

theorem d_pr (c : CInput e s) : PR (d c) :=
  mp_pr (p := reduction c) (q := onlyAxiom e) (a := fun n => instanceAt e (n+2))
    (b := instanceAt s) (reduction_pr c) ((single_scheme_pr e).comp PR.id.succ.succ)
    ((instanceAt_pr e).comp PR.id.succ.succ) (instanceAt_pr s)

theorem d_basicPR (c : CInput e s) : BasicPR (d c) := (d_pr c).standard

theorem uniform_numeric (c : CInput e s) :
    BasicPR (d c) ∧ ∀ k, Prf (.te e) (d c k) (instanceAt s k).code = true ∧
      uses (generate c k) = [k+2] :=
  ⟨d_basicPR c, fun k => ⟨generator_nat c k, generate_uses c k⟩⟩

end LTF.B
