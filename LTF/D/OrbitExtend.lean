import LTF.D.OrbitStep

namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var pow)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (tableOK)
variable {n m : Nat} {Γ : Context n} {s S M N d B k i x : Term n}

def covers (s S N : Term n) := rowSegment (Laver.Arith.next s) S N

theorem coversSub (s S N : Term n) (σ : Laver.Arith.Sub n m) :
    (covers s S N).sub σ = covers (s.sub σ) (S.sub σ) (N.sub σ) := by
  simp only [covers, rowSegment, below, Form.and, Form.ex, Form.sub, okSub, actionSub,
    Term.sub, upTerm, Laver.Arith.next] <;> rfl

theorem shiftCovers (g : Proof Γ (covers s S N)) :
    Proof (raiseCtx Γ) (covers s.lift S.lift N.lift) := by
  have h := shiftProof g
  simp only [Form.lift, coversSub, shiftEq] at h
  exact h

theorem actionAt (g : Proof Γ (covers s S N)) (lt : Proof Γ (.lt x (Laver.Arith.next s))) :
    Proof Γ (.ex (actionF S.lift N.lift (num 1) x.lift (var 0))) := by
  have h := specializeBelow g.snd lt
  simp only [Form.inst, Form.ex, Form.sub, actionSub, Term.sub, upTerm, unplug] at h
  exact h

theorem bigger (g : Proof Γ (covers s S N)) : Proof Γ (.lt s S) := by
  apply Proof.exE (actionAt g (selfNext s))
  simp only [Form.lift, Form.sub, shiftEq]
  exact .fst (.here _ _)

theorem pathLift (d s M k : Term n) :
    (path d s M k).lift = path d.lift s.lift M.lift k.lift := by
  simp only [Form.lift, pathSub, shiftEq]

theorem shiftRoute (h : Proof Γ (route d s M k B x)) :
    Proof (raiseCtx Γ) (route d.lift s.lift M.lift k.lift B.lift x.lift) := by
  have v := shiftProof h
  simp only [Form.lift, routeSub, shiftEq] at v
  exact v

theorem chooseEnd (g : Proof Γ (covers s S N)) (h : Proof Γ (upgrade s S M N d))
    (r : Proof Γ (route d s M k B x)) : Proof Γ (path d S N (Laver.Arith.next k)) := by
  let p := actionF S.lift N.lift (num 1) x.lift (var 0)
  apply Proof.exE (p := p) (actionAt g (ltTrans r.snd.snd.snd (selfNext s)))
  rw [pathLift]
  exact appendRoute (y := var 0) ((shiftChange h).more p) ((shiftRoute r).more p) (.here p _)

theorem extendPath (g : Proof Γ (covers s S N)) (h : Proof Γ (upgrade s S M N d))
    (r : Proof Γ (path d s M k)) : Proof Γ (path d S N (Laver.Arith.next k)) := by
  let p := ends d.lift s.lift M.lift k.lift (var 0)
  apply Proof.exE (p := p) r
  rw [pathLift]
  let q := route d.lift.lift s.lift.lift M.lift.lift k.lift.lift (var 1) (var 0)
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [pathLift]
  exact chooseEnd (B := var 1) (x := var 0)
    ((shiftCovers ((shiftCovers g).more p)).more q)
    ((shiftChange ((shiftChange h).more p)).more q) (.here q _)

theorem specializeStage (r : Proof Γ (stage k s M)) (b : Proof Γ (.neg (.lt d s))) :
    Proof Γ (path d s M k) := by
  have h := r.snd.spec d
  simp only [Form.inst, Form.sub, pathSub, Term.sub, unplug] at h
  exact h.mp b

theorem shiftStage (r : Proof Γ (stage k s M)) :
    Proof (raiseCtx Γ) (stage k.lift s.lift M.lift) := by
  have h := shiftProof r
  simp only [Form.lift, stageSub, shiftEq] at h
  exact h

theorem prolong (g : Proof Γ (covers s S N)) (r : Proof Γ (stage k s M)) :
    Proof Γ (stage (Laver.Arith.next k) S N) := by
  let b := Form.neg (.lt (var 0) S.lift)
  have G := (shiftCovers g).more b
  have R := (shiftStage r).more b
  have h := bigger G
  have l : Proof (b :: raiseCtx Γ) (.neg (.lt (var 0) s.lift)) :=
    .negI (ltTrans (.here _ _) (h.more _)) ((Proof.here b _).more _)
  have k' := specializeStage R l
  exact .pair g.fst (.gen (.intro (extendPath G (.pair h (.pair R.fst
    (.pair G.fst (.here b _)))) k')))

theorem putReachable (r : Proof Γ (stage k s M)) : Proof Γ (reachable k) := by
  apply Proof.exI s
  simp only [Form.inst, levelSub, Term.sub, unplug]
  apply Proof.exI M
  simp only [Form.inst, stageSub, Term.sub, unplug]
  exact r

end LTF.D.Internal.Path
