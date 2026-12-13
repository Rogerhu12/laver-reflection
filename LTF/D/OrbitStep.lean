import LTF.D.OrbitCode

/-! Preserve every old transition in a single larger table, then
append the newly obtained transition. -/
namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var pow)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (tableOK)
variable {n : Nat} {Γ : Context n} {s S M N d B k i x y z : Term n}

theorem nextBelow (k : Term n) (p : Form (n+1)) (old : Proof Γ (below k p))
    (last : Proof Γ (p.inst k)) : Proof Γ (below (Laver.Arith.next k) p) := by
  let b := Form.lt (var 0) (Laver.Arith.next k.lift)
  let Δ := Form.neg p :: b :: raiseCtx Γ
  have small : Proof Δ (.neg (.lt (var 0) k.lift)) :=
    .negI ((((old.fresh.more b).more (.neg p)).more _).mp (.here _ _))
      ((Proof.here (.neg p) _).more _)
  have limit := (Proof.here b (raiseCtx Γ)).more (.neg p)
  have rev : Proof Δ (.neg (.lt k.lift (var 0))) :=
    .negI (limit.more _) (noReverseSucc (.here _ _))
  have e := antisymmGap k.lift (var 0) rev small
  have now : Proof Δ p := by
    rw [← currentInst p]
    apply Proof.replace (p.sub (Sub.shift n).up) e
    rw [liftInst]
    exact ((shiftProof last).more b).more _
  exact .gen (.intro (.reductio now (.here _ _)))

theorem raiseOK (h : Proof Γ (tableOK s M)) :
    Proof (raiseCtx Γ) (tableOK s.lift M.lift) := by
  have k := shiftProof h
  simp only [Form.lift, okSub, shiftEq] at k
  exact k

theorem putHop (h : Proof Γ (crossing d B s M i x y)) : Proof Γ (hop d B s M i) := by
  apply Proof.exI x
  simp only [Form.inst, destinationSub, Term.sub, unplug]
  apply Proof.exI y
  simp only [Form.inst, crossingSub, Term.sub, unplug]
  exact h

theorem putPath (h : Proof Γ (route d s M k B x)) : Proof Γ (path d s M k) := by
  apply Proof.exI B
  simp only [Form.inst, endsSub, Term.sub, unplug]
  apply Proof.exI x
  simp only [Form.inst, routeSub, Term.sub, unplug]
  exact h

def upgrade (s S M N d : Term n) : Form n :=
  .and (.lt s S) (.and (tableOK s M) (.and (tableOK S N) (.neg (.lt d S))))

theorem shiftChange (h : Proof Γ (upgrade s S M N d)) :
    Proof (raiseCtx Γ) (upgrade s.lift S.lift M.lift N.lift d.lift) := by
  have le : Proof (raiseCtx Γ) (Form.neg (.lt d S)).lift := shiftProof h.snd.snd.snd
  simp only [Form.lift, Form.sub, shiftEq] at le
  exact .pair (shiftLess h.fst) (.pair (raiseOK h.snd.fst) (.pair (raiseOK h.snd.snd.fst) le))

theorem positiveBase (h : Proof Γ (upgrade s S M N d)) : Proof Γ (.lt (num 0) d) :=
  ltOfNotGt h.snd.snd.fst.fst h.snd.snd.snd

def extend (d B k z : Term n) := Block.append d B (Laver.Arith.next k) z

theorem keepCrossing (h : Proof Γ (upgrade s S M N d)) (lt : Proof Γ (.lt i k))
    (r : Proof Γ (crossing d B s M i x y)) (z : Term n) :
    Proof Γ (hop d (extend d B k z) S N i) := by
  have l := preserveRead (positiveBase h) r.fst (ltTrans lt (selfNext k)) z
  have u := preserveRead (positiveBase h) r.snd.fst ((bothSucc i k).closed.mp lt) z
  have a := Projection.persist h.fst h.snd.fst h.snd.snd.fst r.snd.snd
  exact putHop (x := x) (y := y) (.pair l (.pair u a))

theorem hopLift (d B s M i : Term n) :
    (hop d B s M i).lift = hop d.lift B.lift s.lift M.lift i.lift := by
  simp only [Form.lift, hopSub, shiftEq]

theorem keepHop (h : Proof Γ (upgrade s S M N d)) (lt : Proof Γ (.lt i k))
    (r : Proof Γ (hop d B s M i)) (z : Term n) :
    Proof Γ (hop d (extend d B k z) S N i) := by
  let p := destination d.lift B.lift s.lift M.lift i.lift (var 0)
  apply Proof.exE (p := p) r
  rw [hopLift]
  let q := crossing d.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0)
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [hopLift]
  exact keepCrossing (B := B.lift.lift) (x := var 1) (y := var 0)
    ((shiftChange ((shiftChange h).more p)).more q) ((shiftLess ((shiftLess lt).more p)).more q)
    (.here q _) z.lift.lift

theorem keepHops (h : Proof Γ (upgrade s S M N d)) (r : Proof Γ (walk d B s M k)) (z : Term n) :
    Proof Γ (below k (hop d.lift (extend d B k z).lift S.lift N.lift (var 0))) := by
  let b := Form.lt (var 0) k.lift
  have k' := (r.snd.fresh.more b).mp (.here _ _)
  exact .gen (.intro (keepHop ((shiftChange h).more b) (.here b _) k' z.lift))

theorem appendRoute (h : Proof Γ (upgrade s S M N d)) (r : Proof Γ (route d s M k B x))
    (a : Proof Γ (actionF S N (num 1) x y)) : Proof Γ (path d S N (Laver.Arith.next k)) := by
  have hd := positiveBase h
  have hy : Proof Γ (.lt y S) := .exE a.snd (by
    simp only [Form.lift, Form.sub, shiftEq]
    exact .fst (.snd (.here _ _)))
  have b := ltOfNotGt hy h.snd.snd.snd
  have endRead := readAppended hd r.fst b
  have prior := preserveRead hd r.snd.snd.fst (selfNext k) y
  have lt : Proof Γ (.lt (num 0) (Laver.Arith.next k)) :=
    ltOfNotGt (selfNext _) (.negI ((cancelSuccLt _ _).closed.mp (.here _ _)) (notLtZero _))
  have start := preserveRead hd r.snd.fst.fst lt y
  refine putPath (B := extend d B k y) (x := y) (.pair (appendBound r.fst b)
    (.pair (.pair start ?_) (.pair endRead hy)))
  refine nextBelow k _ (keepHops h r.snd.fst y) ?_
  simp only [Form.inst, hopSub, Term.sub, unplug]
  exact putHop (x := x) (y := y) (.pair prior (.pair endRead a))

end LTF.D.Internal.Path
