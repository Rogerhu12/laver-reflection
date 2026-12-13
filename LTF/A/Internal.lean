import LTF.A.Generator
import LTF.A.Reverse
import LTF.A.Residual

/-! Closed conditional sentences. All arrows inside PA below are
object-language implications. Backend and trial formulas are parameters. -/
namespace LTF.A.Outer
open Laver.Arith (Term Form Proof PA Context raiseCtx empty sigma ltSentence)

theorem upper_internal (B : Backend) :
    PA (.imp (Generated B) (.imp TruthEquation (.imp (RFN B) ltSentence))) := by
  let Δ : Context 0 := [RFN B, TruthEquation, Generated B]
  have gen : Proof Δ (Generated B) := ((Proof.here _ []).more _).more _
  have eqn : Proof Δ TruthEquation := (Proof.here _ _).more _
  have u : Proof (raiseCtx Δ) (.imp (truth fixed (single (.var 0))) sigma) := eqn.fresh.fst
  have v : Proof (raiseCtx (raiseCtx Δ))
      (.imp (truth fixed (single (.var 1))) sigma.lift) := by
    have v := wk u
    change Proof _ ((Form.imp (truth fixed (single (.var 0))) sigma).sub
      (Laver.Arith.Sub.shift 1)) at v
    rw [Form.sub,truth_sub] at v
    exact v
  have rule : Proof (raiseCtx (raiseCtx Δ)) (clause B fixed (single (.var 1)) (.var 0)) :=
    (specialize B fixed (single (.var 1)) (.var 0)).weak (by
      intro p hp
      have e := List.mem_singleton.mp hp
      subst p
      exact .head _)
  exact .intro (.intro (.intro (.gen (.exE gen.fresh
    (.mp (v.more _) ((rule.more _).mp (.pair (shape_one sigmaBlock _) (.here _ _))))))))

private theorem more_slots (p : Form 0) :
    p.lift.sub (m := 4) (fun _ => .var 0) = p.lift.lift.lift.lift := by
  simp only [Form.lift, form_comp]
  congr 1
  funext i
  exact Fin.elim0 i

theorem lower_internal (B : Backend) (T : Form 3) :
    PA (.imp (Trials T) (.imp (Recovery B T) (.imp ltSentence (RFN B)))) := by
  let Δ : Context 0 := [ltSentence,Recovery B T,Trials T]
  have d : Proof Δ (Trials T) := ((Proof.here _ []).more _).more _
  have f : Proof Δ (Recovery B T) := (Proof.here _ _).more _
  have trial1 := (Proof.mp d (Proof.here _ _)).fresh
  have trial4 : Proof (raiseCtx (raiseCtx (raiseCtx (raiseCtx Δ))))
      (.imp (.lt (.num 0) (.var 0)) (.ex (tri T (.var 1) (.num 0) (.var 0)))) := by
    have h := proof_sub trial1 (m := 4) (fun _ => .var 0)
    simp only [Δ,raiseCtx,List.map_cons,List.map_nil,more_slots,Form.sub,Form.ex,tri_sub] at h
    exact h
  apply Proof.intro
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  have plan := f.fresh.fresh.fresh
  have need := (plan.more (accepted B (.var 2) (.var 1) (.var 0))).mp (.here _ _)
  apply Proof.exE need
  change Proof _ ((truth (.var (2 : Fin 3)) (.var 1)).sub (Laver.Arith.Sub.shift 3))
  rw [truth_sub,term_shift,term_shift]
  exact useZero (T := T) (l := .var 0) (.snd (.here _ _))
    (((trial4.more _).more _).mp (.fst (.here _ _)))

theorem internal (B : Backend) (graph : Form 2) (T : Form 3) :
    PA (.imp (GraphRun B graph) (.imp TruthEquation
        (.imp (Trials T) (.imp (Recovery B T) (goal B))))) := by
  let Δ : Context 0 := [Recovery B T, Trials T, TruthEquation, GraphRun B graph]
  have gen : Proof Δ (GraphRun B graph) := (((Proof.here _ []).more _).more _).more _
  have eqn : Proof Δ TruthEquation := ((Proof.here _ _).more _).more _
  have d : Proof Δ (Trials T) := (Proof.here _ _).more _
  have f : Proof Δ (Recovery B T) := Proof.here _ _
  have checkedGen := (generated_imp B graph).closed.mp gen
  have lower' := ((lower_internal B T).closed.mp d).mp f
  have upper' := ((upper_internal B).closed.mp checkedGen).mp eqn
  exact .intro (.intro (.intro (.intro (.pair lower' upper'))))

theorem assemble_from_matrix (B : Backend) (graph : Form 2) (T : Form 3)
    (g : PA (GraphRun B graph)) (cut : PA DropTwo) (bd : PA MatrixEquation)
    (d : PA (Trials T)) (r : PA (Recovery B T)) : PA (goal B) :=
  ((((internal B graph T).mp g).mp (truth_of_matrix cut bd)).mp d).mp r

end LTF.A.Outer
