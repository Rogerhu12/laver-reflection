import LTF.B.Uniform

namespace LTF.B
open Laver.Arith Internal
variable {n m : Nat} {Γ : Context n}

/-- Reduction of every instruction of the numerical checker to the
contextual primitive recursion calculus. -/
theorem Raw.A.basic (a : Raw.A) : BasicPR a.run := by
  induction a with
  | id => exact .id
  | lit i => exact .const i
  | hd _ h => exact BasicPR.fst.comp h
  | tl _ h => exact BasicPR.snd.comp h
  | pair _ _ h g => exact h.pair g
  | add _ _ h g => exact h.add g
  | sub _ _ h g => exact h.sub g
  | comp _ _ h g => exact h.comp g
  | ite a b y z ha hb hy hz =>
    apply (((ha.sub hb).add (hb.sub ha)).ifz hy hz).congr
    intro x
    have h : a.run x - b.run x + (b.run x - a.run x) = 0 ↔
        a.run x = b.run x := by omega
    simp only [h,run_ite]
  | prim b k f hb hk hf =>
    have h := hf.comp (BasicPR.id.weaken.pair (.pair .index .prev))
    apply (hb.prec h hk).congr
    intro x
    rw [run_prim]
    induction k.run x with
    | zero => rfl
    | succ i ih => rw [basicRec,Raw.recN_succ,ih]

theorem prfTE_primitive : BasicPR (Raw.verify embedding).run ∧
    ∀ d q : Nat, (Raw.verify embedding).run (cons d q) = 1 ↔ Prf_TE d q = true :=
  ⟨Raw.A.basic _,Raw.verify_iff embedding⟩

/-- Two slots, index first and proof number second. Projection does not
consult the verifier. -/
def graphAt (c : UpperInput) (k r : Term n) := Output.conclusion c k r
def dGraph (c : UpperInput) : Form 2 := graphAt c (.var 0) (.var 1)

theorem sub_graphAt (c : UpperInput) (s : Sub n m) (k r : Term n) :
    (graphAt c k r).sub s = graphAt c (k.sub s) (r.sub s) :=
  Output.sub_conclusion c s _ _

theorem dGraph_sub (c : UpperInput) (s : Sub 2 n) :
    (dGraph c).sub s = graphAt c (s 0) (s 1) :=
  sub_graphAt c s _ _

theorem graphAt_eval (c : UpperInput) (ρ : Env n) (k r : Term n) :
    (graphAt c k r).eval ρ ↔ r.eval ρ = d c (k.eval ρ) := by
  simp only [graphAt,Output.conclusion,Form.eval_ex,output_eval,Term.eval_lift,Term.eval,push,Fin.cases_zero]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨sigmaCode (k.eval ρ),h,rfl⟩⟩

theorem dGraph_spec (c : UpperInput) (ρ : Env 2) :
    (dGraph c).eval ρ ↔ ρ 1 = d c (ρ 0) := graphAt_eval c ρ _ _

theorem graph_intro (c : UpperInput) (k r q : Term n) (h : Proof Γ (outputGraph c k r q)) :
    Proof Γ (graphAt c k r) := by
  refine Proof.exI q ?_
  rw [Form.inst,sub_outputGraph,plug_term,plug_term]
  exact h

theorem dGraph_total (c : UpperInput) :
    PA (.all (.ex (graphAt c (.var 1) (.var 0)))) :=
  output_total c

end LTF.B
