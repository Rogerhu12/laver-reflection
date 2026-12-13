import LTF.D.Graph
import LTF.D.Square
import LTF.D.Column

/-! Assemble the four bounded witnesses of the actual distributivity
formula from the digit graph. The two ways to obtain the last value
give the same digit by injectivity of the representative map. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Coordinates (withWitness)
variable {n : Nat} {Γ : Context n} {h M N a b c x y z w : Term n}

def selected (h M N a b x : Term n) : Form n :=
  .and (.lt x h) (.and (image h M a b x) (C h N a b x))

theorem liftSelected (p : Form (n+1)) (t : Proof Γ (selected h M N a b x)) :
    Proof (p :: raiseCtx Γ) (selected h.lift M.lift N.lift a.lift b.lift x.lift) :=
  .pair ((shiftLess t.fst).more p)
    (.pair ((raiseImage t.snd.fst).more p) ((raiseEntry t.snd.snd).more p))

def atThree (h M N a b c : Term n) : Form n :=
  .and (graph h M N) (.and (valid (add h h) M) (.and (.lt (num 1) h)
    (.and (.lt a h) (.and (.lt b h) (.lt c h)))))

theorem liftThree (p : Form (n+1)) (r : Proof Γ (atThree h M N a b c)) :
    Proof (p :: raiseCtx Γ) (atThree h.lift M.lift N.lift a.lift b.lift c.lift) := by
  have k := shiftProof r
  simp only [atThree, Form.lift, Form.and, Form.sub, validSub, graphSub, Term.sub, shiftEq] at k
  exact k.more p

theorem graphLast (r : Proof Γ (atThree h M N a b c))
    (i : Proof Γ (selected h M N b c x)) (j : Proof Γ (selected h M N a b y))
    (k : Proof Γ (selected h M N a c z)) (u : Proof Γ (selected h M N a x w)) :
    Proof Γ (C h N y z w) := by
  let p := selected h.lift M.lift N.lift y.lift z.lift (var 0)
  apply Proof.exE (p := p) (graphAt r.fst j.fst k.fst)
  rw [entryLift]
  have s := liftThree p r
  have bds := s.snd.snd.snd
  have l := liftSelected p i
  have m := liftSelected p j
  have o := liftSelected p k
  have t := liftSelected p u
  have q := Proof.here p (raiseCtx Γ)
  have sq : Proof (p :: raiseCtx Γ) (square h.lift M.lift a.lift b.lift c.lift
      x.lift y.lift z.lift w.lift (var 0)) :=
    .pair (.pair s.snd.fst s.snd.snd.fst)
      (.pair (.pair (.pair bds.fst bds.snd.fst) (.pair bds.snd.snd l.fst))
        (.pair (.pair (.pair m.fst o.fst) (.pair t.fst q.fst))
          (.pair l.snd.fst (.pair m.snd.fst (.pair o.snd.fst (.pair t.snd.fst q.snd.fst))))))
  exact moveEntry q.snd.snd (sym (squareEq sq))

theorem graphDistrib (g : Proof Γ (graph h M N)) (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) : Proof Γ (distribF h N).toForm := by
  let p := Form.lt (var 0) h.lift
  let q := Form.lt (var 0) h.lift.lift
  let t := Form.lt (var 0) h.lift.lift.lift
  apply Proof.gen
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  let Δ := t :: raiseCtx (q :: raiseCtx (p :: raiseCtx Γ))
  have r : Proof Δ (atThree h.lift.lift.lift M.lift.lift.lift N.lift.lift.lift
      (var 2) (var 1) (var 0)) :=
    .pair ((shiftGraph ((shiftGraph ((shiftGraph g).more p)).more q)).more t)
    (.pair ((validLift ((validLift ((validLift f).more p)).more q)).more t)
    (.pair ((shiftLess ((shiftLess ((shiftLess hh).more p)).more q)).more t)
    (.pair ((shiftLess ((shiftLess (Proof.here p _)).more q)).more t)
    (.pair ((shiftLess (Proof.here q _)).more t) (Proof.here t _)))))
  let h₃ := h.lift.lift.lift
  let m₃ := M.lift.lift.lift
  let n₃ := N.lift.lift.lift
  let px := selected h₃.lift m₃.lift n₃.lift (var 2) (var 1) (var 0)
  let py := selected h₃.lift.lift m₃.lift.lift n₃.lift.lift (var 4) (var 3) (var 0)
  let pz := selected h₃.lift.lift.lift m₃.lift.lift.lift n₃.lift.lift.lift (var 5) (var 3) (var 0)
  let pw := selected h₃.lift.lift.lift.lift m₃.lift.lift.lift.lift n₃.lift.lift.lift.lift
    (var 6) (var 3) (var 0)
  have b₀ := r.snd.snd.snd
  apply withWitness (p := px) (graphAt r.fst b₀.snd.fst b₀.snd.snd)
  have i := Proof.here px (raiseCtx Δ)
  refine .pair i.fst ?_
  have s := liftThree px r
  have b₁ := s.snd.snd.snd
  apply withWitness (p := py) (graphAt s.fst b₁.fst b₁.snd.fst)
  have j := Proof.here py (raiseCtx (px :: raiseCtx Δ))
  refine .pair j.fst ?_
  have v := liftThree py s
  have b₂ := v.snd.snd.snd
  apply withWitness (p := pz) (graphAt v.fst b₂.fst b₂.snd.snd)
  have k := Proof.here pz (raiseCtx (py :: raiseCtx (px :: raiseCtx Δ)))
  refine .pair k.fst ?_
  have d := liftThree pz v
  have x := liftSelected pz (liftSelected py i)
  apply withWitness (p := pw) (graphAt d.fst d.snd.snd.snd.fst x.fst)
  have u := Proof.here pw (raiseCtx (pz :: raiseCtx (py :: raiseCtx (px :: raiseCtx Δ))))
  have l := liftSelected pw x
  have m := liftSelected pw (liftSelected pz j)
  have o := liftSelected pw k
  exact .pair u.fst (.pair l.snd.snd (.pair m.snd.snd (.pair o.snd.snd
    (.pair u.snd.snd (graphLast (liftThree pw d) l m o u)))))

end LTF.D.Internal.Step
