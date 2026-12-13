import LT.Reflection

/-! Syntactic PA derivations. No evaluation in the standard model is used.
All parameters of the instance may occur in the n outer slots. -/

namespace LTF.F.Internal
open Laver.Arith

variable {n : Nat} {Γ : Context n}

/-- Slot 0 is a length minus one. Slot 1 is new in the ambient context. -/
def skip (p : Form (n+1)) : Form (n+2) := p.sub (Sub.shift n).up

/-- At every requested tail length k and prefix length m, a failure
of the command at k gives a realization with fresh names at m.
The old length premise sits inside both binders. -/
def edge (old cmd add : Form (n+1)) : Form n :=
  .all (.all (.imp (Form.all old).lift.lift (.imp (.neg cmd.lift) (skip add))))

theorem reject {old cmd add : Form (n+1)} (live : Proof Γ (.all old))
    (split : Proof Γ (edge old cmd add)) (dead : Proof Γ (.neg (.all add))) :
    Proof Γ (.all cmd) := by
  have rule : Proof Γ (.imp (.all old) (.imp (.neg (.all add)) (.all cmd))) := by
    apply Proof.intro
    apply Proof.intro
    have e := ((split.more (.all old)).more (.neg (.all add))).fresh.fresh
    apply Proof.gen
    apply Proof.reductio (q := (Form.all add).lift)
    · change Proof _ (.all (skip add))
      apply Proof.gen
      exact ((e.more (Form.neg cmd).lift).mp (.hyp (by
        simp [raiseCtx, Form.lift, Form.sub]))).mp (.here _ _)
    · exact .hyp (by simp [raiseCtx, Form.lift, Form.sub])
  exact (rule.mp live).mp dead

theorem extract {old cmd add : Form (n+1)} (live : Proof Γ (.all old))
    (split : Proof Γ (edge old cmd add)) (blocked : Proof Γ (.neg (.all cmd))) :
    Proof Γ (.all add) := by
  apply Proof.reductio (q := .all cmd)
  · exact reject (live.more _) (split.more _) (.here _ _)
  · exact blocked.more _

/-- If neither sign works, both refusals would coexist. -/
theorem decideSign {old pos neg ka kb : Form (n+1)}
    (live : Proof Γ (.all old)) (left : Proof Γ (edge old ka pos))
    (right : Proof Γ (edge ka kb neg)) (dual : Proof Γ (.neg (.all kb))) :
    Proof Γ (.imp (.neg (.all pos)) (.all neg)) := by
  apply Proof.intro
  exact extract (reject (live.more _) (left.more _) (.here _ _)) (right.more _) (dual.more _)

/-- Discharge an entire coded prefix by one application of object induction.
The invariant can include an existential stage bound and an assignment. -/
theorem collect {ok inv : Form (n+1)} (inputs : Proof Γ (.all ok))
    (nil : Proof Γ (inv.inst (.num 0)))
    (step : Proof Γ (.all (.imp ok (.imp inv (inv.sub (succSub n)))))) :
    Proof Γ (.all inv) := by
  apply Proof.mp ((Proof.base (.induction inv)).mp nil)
  exact .gen (step.fresh.mp inputs.fresh)

/-- Formula codes and assignment codes can be extra free slots. The frame
argument updates under a new variable without closing over its value. -/
theorem transport {src dst : Form (n+1)}
    (pos : Proof Γ (.all (.imp src (.imp (.neg dst) (.neg src)))))
    (neg : Proof Γ (.all (.imp dst (.imp (.neg src) (.neg dst))))) :
    Proof Γ (.all (.iff src dst)) := by
  apply Proof.gen
  apply Proof.pair
  · apply Proof.intro
    apply Proof.reductio (q := src)
    · exact (Proof.here src _).more _
    · exact (((pos.fresh.more _).mp (.here _ _)).more _).mp (.here _ _)
  · apply Proof.intro
    apply Proof.reductio (q := dst)
    · exact (Proof.here dst _).more _
    · exact (((neg.fresh.more _).mp (.here _ _)).more _).mp (.here _ _)

#check reject
#check collect
#print axioms reject
#print axioms decideSign
#print axioms collect
#print axioms transport
end LTF.F.Internal
