import LTF.D.SelectBands

/-! Close the construction in the arithmetic proof calculus. The
number of transitions in the long orbit is itself an arithmetic
term. One additional transition makes the last required address
a strict interior index. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Path (height reachable stage ends route)
open LTF.D.Internal.Supply (tableOK)

variable {n : Nat} {Γ : Context n} {k K s M B : Term n}

def orbitLength (k : Term n) : Term n :=
  let H := height k
  Laver.Arith.next (point H (targetIndex (Laver.Arith.next k)) H)

theorem fromEnds (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (e : Proof Γ (ends s s M K B))
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k)))) :
    Proof Γ (demand k) := by
  let p := route s.lift s.lift M.lift K.lift B.lift (var 0)
  apply Proof.exE (p := p) e
  rw [demandLift]
  have l := (raiseLevels levels).more p
  have t := (Path.raiseOK f).more p
  have w := (Proof.here p (raiseCtx Γ)).snd.fst
  exact fromOrbit (k := k.lift) l t (strictColumn l t w) w ((raiseCovered r).more p)

theorem fromStage (levels : Proof Γ (allLevels n)) (f : Proof Γ (stage K s M))
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k)))) :
    Proof Γ (demand k) := by
  let p := ends s.lift s.lift M.lift K.lift (var 0)
  apply Proof.exE (p := p) (Path.specializeStage f (irreflexive s))
  rw [demandLift]
  exact fromEnds (k := k.lift) ((raiseLevels levels).more p) ((Path.raiseOK f.fst).more p)
    (Proof.here p _) ((raiseCovered r).more p)

theorem fromLength (k : Term n) (levels : Proof Γ (allLevels n))
    (h : Proof Γ (reachable (orbitLength k))) : Proof Γ (demand k) := by
  let p := Path.level (orbitLength k.lift) (var 0)
  let q := stage (orbitLength k.lift.lift) (var 1) (var 0)
  apply Proof.exE (p := p) h
  rw [demandLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [demandLift]
  exact fromStage (k := k.lift.lift) ((raiseLevels ((raiseLevels levels).more p)).more q)
    (Proof.here q _) (selfNext _)

theorem demandHere : demand (var 0 : Term 1) = Coordinates.blockAtLength := by
  have e : (fun _ : Fin 1 => (var 0 : Term 1)) = Supply.raise 1 0 := by
    funext i
    have h : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  rw [demand, e, Supply.identitySub]

theorem blocksProof : PA Coordinates.blockSentence := by
  apply Proof.intro
  apply Proof.gen
  rw [← demandHere]
  have l := raiseLevels ((levelsProof.more ltSentence).mp (.here _ _))
  apply fromLength (var 0) l
  let a := orbitLength (var 0 : Term 1)
  have h := (shiftProof ((Path.proof.more ltSentence).mp (.here _ _))).spec a
  change Proof (raiseCtx [ltSentence]) (((reachable (var 0 : Term 1)).sub
    (Sub.shift 0).up).inst a) at h
  rw [Form.inst, Supply.composed, Path.reachableSub] at h
  exact h

end LTF.D.Internal.Exact

namespace LTF.D

open Laver.Arith

/-- Uniform arithmetic supply of the unpacked trial coordinates. -/
theorem coordinates : PA Internal.Supply.dataSentence :=
  Internal.Coordinates.blockData.mp Internal.Exact.blocksProof

/-- Packing for the checker with only the length parameter. -/
theorem supply : PA Internal.Supply.supply :=
  Internal.Supply.packTrial.mp coordinates

/-- The single unused slot outside the realization and length binders. -/
theorem supplyWindow : PA Internal.Supply.supply3 :=
  Internal.Supply.packWindow.mp coordinates

/-- The additional slots are inert for the trial checker. -/
theorem supplyTriple : PA Internal.Supply.supply5 :=
  Internal.Supply.packTriple.mp coordinates

end LTF.D
