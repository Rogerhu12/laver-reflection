import LTF.B.Program
import LTF.B.Wire
import LTF.B.PR

/-!
# Numerical primitive recursion for formula and proof templates

Two state components track the two numeral formulas. The tape compiler
operates on *numbers*, even for arbitrary register contents, so that it can
itself be used as a numerical iteration body. Its agreement theorem only
requires actual tapes for the two starting registers.
-/
namespace LTF.B

namespace PR

theorem node1 (tag : Nat) {a : Nat → Nat} (ha : PR a) :
    PR (fun n => node tag [a n]) :=
  (const tag).pair (ha.pair (.const 0))

theorem node2 (tag : Nat) {a b : Nat → Nat} (ha : PR a) (hb : PR b) :
    PR (fun n => node tag [a n, b n]) :=
  (const tag).pair (ha.pair (hb.pair (.const 0)))

theorem node3 (tag : Nat) {a b c : Nat → Nat} (ha : PR a) (hb : PR b) (hc : PR c) :
    PR (fun n => node tag [a n, b n, c n]) :=
  (const tag).pair (ha.pair (hb.pair (hc.pair (.const 0))))

end PR

/-- Raw code of the abbreviation ∃v (a ∧ b). -/
def packCode (v a b : Nat) : Nat :=
  node 2 [node 4 [v, node 3 [a, node 2 [b]]]]

theorem pack_code (v : Nat) (a b : Fm) :
    (pack v a b).code = packCode v a.code b.code := rfl

theorem packCode_pr (v : Nat) {a b : Nat → Nat} (ha : PR a) (hb : PR b) :
    PR (fun n => packCode v (a n) (b n)) :=
  .node1 2 (.node2 4 (.const v) (.node2 3 ha (.node1 2 hb)))

theorem pack_pr (v : Nat) {a b : Nat → Fm} (ha : PR (fun n => (a n).code))
    (hb : PR (fun n => (b n).code)) :
    PR (fun n => (pack v (a n) (b n)).code) :=
  packCode_pr v ha hb

namespace NumeralPR

def state (n : Nat) : Nat := cons (nm n 0).code (nm n 1).code

def advance (s : Nat) : Nat :=
  cons (packCode 1 (tl s) (succAt 1 0).code)
       (packCode 0 (hd s) (succAt 0 1).code)

theorem advance_pr : PR advance :=
  (packCode_pr 1 .snd (.const _)).pair (packCode_pr 0 .fst (.const _))

theorem invariant_step (n : Nat) : advance (state n) = state (n+1) := by
  simp only [state, advance, hd_cons, tl_cons, nm, Nat.sub_zero, Nat.sub_self, pack_code]

private theorem iter_invariant (f s : Nat → Nat) (h : ∀ i, f (s i) = s (i+1)) (n : Nat) :
    iterN f (s 0) n = s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterN, ih, h]

theorem invariant (n : Nat) : iterN advance (state 0) n = state n :=
  iter_invariant advance state invariant_step n

theorem zero_pr : PR (fun n => (nm n 0).code) :=
  (PR.fst.comp (advance_pr.iter (state 0))).congr (fun n => by rw [invariant, state, hd_cons])

end NumeralPR

theorem nm_pr (v : Nat) : PR (fun n => (nm n v).code) := by
  cases v with
  | zero => exact NumeralPR.zero_pr
  | succ w =>
    have hp := packCode_pr 0 (NumeralPR.zero_pr.comp (PR.id.sub (.const 1)))
      (.const (succAt 0 (w+1)).code)
    refine (PR.id.ifz (.const (emptyAt (w+1)).code) hp).congr ?_
    intro n
    cases n with
    | zero => simp only [ite_true, nm]
    | succ n =>
      have hw : 1 - (w+1) = 0 := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nm, hw, pack_code]

theorem X.eval_pr (a : X) : PR (fun n => (a.eval n).code) := by
  induction a with
  | lit a => exact .const a.code
  | num v => exact nm_pr v
  | neg a ih => exact .node1 2 ih
  | imp a b ha hb => exact .node2 3 ha hb
  | all v a ha => exact .node2 4 (.const v) ha

theorem instanceAt_pr (u : Unary) : PR (fun n => (instanceAt u n).code) :=
  (X.goal u).eval_pr

theorem single_pr {o : Nat → Origin} {a : Nat → Fm}
    (ho : PR (fun n => (o n).code)) (ha : PR (fun n => (a n).code)) :
    PR (fun n => tapeCode (single (o n) (a n))) :=
  (PR.node2 0 ha (.node1 0 ho)).pair (.const 0)

theorem single_scheme_pr (u : Unary) :
    PR (fun n => tapeCode (single (.scheme n) (instanceAt u n))) :=
  single_pr (o := fun n => .scheme n) (a := instanceAt u) (.node1 8 .id) (instanceAt_pr u)

/-- The first premise must be addressed past the entire second tape. -/
def mpCode (p q a b : Nat) : Nat :=
  cons (node 0 [b, node 1 [lenCode q, 0, a]]) (appCode q p)

theorem mpCode_pr {p q a b : Nat → Nat} (hp : PR p) (hq : PR q) (ha : PR a)
    (hb : PR b) : PR (fun n => mpCode (p n) (q n) (a n) (b n)) :=
  (PR.node2 0 hb (.node3 1 (.comp .length hq) (.const 0) ha)).pair (hq.append hp)

@[simp] theorem mpCode_correct (p q : Tape) (a b : Fm) :
    mpCode (tapeCode p) (tapeCode q) a.code b.code = tapeCode (applyMP p q a b) := by
  rw [mpCode, tapeCode, tapeCode, lenCode_encList, appCode_encList]
  rfl

theorem mp_pr {p q : Nat → Tape} {a b : Nat → Fm}
    (hp : PR (fun x => tapeCode (p x))) (hq : PR (fun x => tapeCode (q x)))
    (ha : PR (fun x => (a x).code)) (hb : PR (fun x => (b x).code)) :
    PR (fun x => tapeCode (applyMP (p x) (q x) (a x) (b x))) :=
  (mpCode_pr hp hq ha hb).congr (fun _ => mpCode_correct ..)

def genCode (p x a : Nat) : Nat :=
  cons (node 0 [node 4 [x, a], node 2 [0, x, a]]) p

theorem genCode_pr (x : Nat) {p a : Nat → Nat} (hp : PR p) (ha : PR a) :
    PR (fun n => genCode (p n) x (a n)) :=
  (PR.node2 0 (.node2 4 (.const x) ha) (.node3 2 (.const 0) (.const x) ha)).pair hp

@[simp] theorem genCode_correct (p : Tape) (x : Nat) (a : Fm) :
    genCode (tapeCode p) x a.code = tapeCode (applyGen p x a) := rfl

namespace Plan

open X

/-- Numeric extension to every pair of input numbers. No validity oracle
and no formula or proof decoder are needed in the iteration body. -/
def runCode (n re ro : Nat) : Plan → Nat
  | .const p => tapeCode p
  | .old v => if v = 0 then re else ro
  | .selfInst x a => tapeCode (single (.inst x x (a.eval n)) ((imp (all x a) a).eval n))
  | .k a b => tapeCode (single (.k (a.eval n) (b.eval n)) ((imp a (imp b a)).eval n))
  | .s a b d => tapeCode (single (.s (a.eval n) (b.eval n) (d.eval n))
      ((imp (imp a (imp b d)) (imp (imp a b) (imp a d))).eval n))
  | .c a b => tapeCode (single (.contra (a.eval n) (b.eval n))
      ((imp (imp (neg b) (neg a)) (imp a b)).eval n))
  | .dist x a b => tapeCode (single (.dist x (a.eval n) (b.eval n))
      ((imp (all x (imp a b)) (imp a (all x b))).eval n))
  | .mp a b p q => mpCode (p.runCode n re ro) (q.runCode n re ro)
      (a.eval n).code (b.eval n).code
  | .gen x a p => genCode (p.runCode n re ro) x (a.eval n).code

@[simp] theorem runCode_correct (p : Plan) (n : Nat) (r : Reg) :
    p.runCode n (tapeCode r.even) (tapeCode r.odd) = tapeCode (p.run n r) := by
  induction p with
  | old v => by_cases h : v = 0 <;> simp [runCode, run, Reg.get, h]
  | mp a b p q hp hq => rw [runCode, run, hp, hq, mpCode_correct]
  | gen x a p hp => rw [runCode, run, hp, genCode_correct]
  | _ => rfl

theorem runCode_pr (p : Plan) {i re ro : Nat → Nat} (hi : PR i) (he : PR re) (ho : PR ro) :
    PR (fun x => p.runCode (i x) (re x) (ro x)) := by
  have ev (a : X) : PR (fun x => (a.eval (i x)).code) := a.eval_pr.comp hi
  induction p with
  | const p => exact .const (tapeCode p)
  | old v => by_cases h : v = 0 <;> simp [runCode, h, he, ho]
  | selfInst x a =>
    simp only [runCode]
    apply single_pr
    · exact .node3 3 (.const x) (.const x) (ev a)
    · exact ev _
  | k a b =>
    simp only [runCode]
    apply single_pr
    · exact .node2 0 (ev a) (ev b)
    · exact ev _
  | s a b c =>
    simp only [runCode]
    apply single_pr
    · exact .node3 1 (ev a) (ev b) (ev c)
    · exact ev _
  | c a b =>
    simp only [runCode]
    apply single_pr
    · exact .node2 2 (ev a) (ev b)
    · exact ev _
  | dist x a b =>
    simp only [runCode]
    apply single_pr
    · exact .node3 4 (.const x) (ev a) (ev b)
    · exact ev _
  | mp a b p q hp hq => exact mpCode_pr hp hq (ev a) (ev b)
  | gen x a p hp => exact genCode_pr x hp (ev a)

theorem run_pr (p : Plan) {i : Nat → Nat} {r : Nat → Reg} (hi : PR i)
    (he : PR (fun x => tapeCode (r x).even)) (ho : PR (fun x => tapeCode (r x).odd)) :
    PR (fun x => tapeCode (p.run (i x) (r x))) :=
  (p.runCode_pr hi he ho).congr (fun x => p.runCode_correct (i x) (r x))

end Plan
end LTF.B
