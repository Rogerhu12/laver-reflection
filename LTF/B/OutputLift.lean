import LTF.B.Output

/-!
# Transporting a proof invariant through the final instruction

A simultaneous invariant may contain both reachability and facts about
the proof registers. The final deduction uses both facts on the *same*
state variable. Both output witnesses are then shared by the graph of
computation and the relation to be established.
-/
namespace LTF.B.Internal
open Laver.Arith

structure OutRel where
  atO : {n : Nat} → Term n → Term n → Term n → Form n
  subst : ∀ {n m} (s : Sub n m) (k d q : Term n),
    (atO k d q).sub s = atO (k.sub s) (d.sub s) (q.sub s)

variable {n m : Nat} {Γ : Context n}

namespace OutRel
variable (R : OutRel)

def conclusion (k r : Term n) : Form n := .ex (R.atO k.lift r.lift (.var 0))

def someO (k : Term n) : Form n := .ex (R.conclusion k.lift (.var 0))

def total : Form 0 := .all (R.someO (.var 0))

def withGraph (c : UpperInput) : OutRel where
  atO k r q := .and (outputGraph c k r q) (R.atO k r q)
  subst s k r q := by
    simp only [Form.and, Form.sub, sub_outputGraph, R.subst]

/-- ∀ k ∃ r ∃ q, graph(k,r,q) ∧ R(k,r,q). -/
def certified (c : UpperInput) : Form 0 := (R.withGraph c).total

theorem sub_conclusion (s : Sub n m) (k r : Term n) :
    (R.conclusion k r).sub s = R.conclusion (k.sub s) (r.sub s) := by
  simp only [conclusion, Form.ex, Form.sub, R.subst, up_term]
  rfl

theorem sub_someO (s : Sub n m) (k : Term n) :
    (R.someO k).sub s = R.someO (k.sub s) := by
  simp only [someO, Form.ex, Form.sub, sub_conclusion, up_term]
  rfl

theorem introO (k r q : Term n) (h : Proof Γ (R.atO k r q)) : Proof Γ (R.someO k) := by
  refine Proof.exI r ?_
  rw [Form.inst, sub_conclusion, plug_term]
  change Proof Γ (R.conclusion k r)
  refine Proof.exI q ?_
  rw [Form.inst, R.subst, plug_term, plug_term]
  exact h

/-- Elimination with both witnesses available under fresh binders. -/
theorem elimO (k : Term n) (p : Form n)
    (e : Proof [R.atO k.lift.lift (.var 1) (.var 0)] p.lift.lift)
    (h : Proof Γ (R.someO k)) : Proof Γ p := by
  refine .exE h (.exE (.here _ _) ?_)
  exact e.weak (by simp; exact .inl rfl)

theorem forgetGraph (c : UpperInput) (h : PA (R.certified c)) : PA R.total := by
  apply Proof.gen
  refine (R.withGraph c).elimO (.var 0) _ ?_ (Proof.fresh h)
  rw [Form.lift, Form.lift, sub_someO, sub_someO]
  exact R.introO _ (.var 1) (.var 0) (.snd (.here _ _))

private theorem specialize_pair (a b : Nat) (F : Nat → Nat → Prop) :
    (∃ r q, (r = a ∧ q = b) ∧ F r q) ↔ F a b := by
  constructor
  · rintro ⟨r,q,⟨rfl,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem certified_eval (c : UpperInput) :
    (R.certified c).eval empty ↔
      ∀ k, (R.atO (n := 3) (.var 2) (.var 1) (.var 0)).eval
        (push (sigmaCode k) (push (d c k) (push k empty))) := by
  change (Form.all (.ex (.ex (.and (outputGraph c (.var 2) (.var 1) (.var 0))
    (R.atO (.var 2) (.var 1) (.var 0)))))).eval empty ↔ _
  rw [Form.eval]
  apply forall_congr'
  intro k
  simp only [Form.eval_ex, Form.eval_and, output_eval]
  change (∃ r q, (r = d c k ∧ q = sigmaCode k) ∧
    (R.atO (n := 3) (.var 2) (.var 1) (.var 0)).eval (push q (push r (push k empty)))) ↔ _
  exact specialize_pair (d c k) (sigmaCode k) fun r q =>
    (R.atO (n := 3) (.var 2) (.var 1) (.var 0)).eval (push q (push r (push k empty)))

end OutRel

/-- Uniform transport inside PA. The supplied premises are derivations,
including a closed zero case and a local deduction from the invariant. -/
theorem output_transport (c : UpperInput) (P : Rel 9) (R : OutRel) (total : PA P.total)
    (base : PA (R.atO (.num 0) (.num (d c 0)) (.num (sigmaCode 0))))
    (reach : ∀ {n} (j : Term n) (v : Vec 9 n), Proof [P.atV j v] (Trace.reach machine j v))
    (finish : ∀ {n} (j : Term n) (v : Vec 9 n),
      Proof [P.atV j v] (R.atO (next j)
        ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v))) :
    PA (R.certified c) := by
  let W := R.withGraph c
  let f := W.someO (n := 1) (.var 0)
  change PA (.all f)
  refine .mp (.mp (.base (.induction f)) ?_) (.gen (.intro ?_))
  · unfold f
    rw [Form.inst, OutRel.sub_someO]
    exact W.introO _ (.num (d c 0)) (.num (sigmaCode 0))
      (.pair (Output.left (.pair (.refl _) (.pair (.refl _) (.refl _)))) base)
  · unfold f
    rw [OutRel.sub_someO]
    have h : Proof (n := 1) [] (P.someV (.var 0)) := total.fresh
    refine P.elimV (.var 0) _ ?_ h.closed
    intro m s v
    rw [OutRel.sub_someO]
    let j := (Term.var (n := 1) 0).sub s
    exact W.introO (next j) ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v)
      (.pair (Output.graph_step c j v (reach j v)) (finish j v))

end LTF.B.Internal
