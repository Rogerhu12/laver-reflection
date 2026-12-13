import LT.Reflection

/-! Structural metatheorems for the shared outer calculus. -/
namespace LTF.A.Outer
open Laver.Arith

variable {n m l : Nat}

def ids : Sub n n := Term.var
def compose (τ : Sub m l) (s : Sub n m) : Sub n l := fun i => (s i).sub τ

@[simp] theorem term_id (t : Term n) : t.sub ids = t := by
  induction t <;> simp_all [Term.sub, ids]
@[simp] theorem term_shift (t : Term n) : t.sub (.shift n) = t.lift := by
  induction t <;> simp_all [Term.sub, Sub.shift, Term.lift]

theorem lift_sub (s : Sub n m) (t : Term n) :
    t.lift.sub s.up = (t.sub s).lift := by
  induction t <;> simp_all [Term.sub, Term.lift, Sub.up]

@[simp] theorem lift_plug (t u : Term n) : t.lift.sub (.plug u) = t := by
  induction t <;> simp_all [Term.sub, Term.lift, Sub.plug]

theorem term_comp (t : Term n) (s : Sub n m) (τ : Sub m l) :
    (t.sub s).sub τ = t.sub (compose τ s) := by
  induction t <;> simp_all [Term.sub, compose]

@[simp] theorem up_comp (τ : Sub m l) (s : Sub n m) :
    compose τ.up s.up = (compose τ s).up := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact lift_sub τ (s j)

@[simp] theorem up_ids : (ids (n := n)).up = ids := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem form_id (p : Form n) : p.sub ids = p := by
  induction p <;> simp_all [Form.sub]

theorem form_comp (p : Form n) (s : Sub n m) (τ : Sub m l) :
    (p.sub s).sub τ = p.sub (compose τ s) := by
  induction p generalizing m l <;> simp_all [Form.sub, term_comp]

@[simp] theorem lift_inst (p : Form n) (t : Term n) : p.lift.inst t = p := by
  rw [Form.lift,Form.inst,form_comp]
  exact form_id p

@[simp] theorem form_lift_sub (p : Form n) (s : Sub n m) :
    p.lift.sub s.up = (p.sub s).lift := by
  rw [Form.lift, Form.lift, form_comp, form_comp]
  apply congrArg (fun a => p.sub a)
  funext i
  exact (term_shift (s i)).symm

theorem sub_inst (p : Form (n+1)) (t : Term n) (s : Sub n m) :
    (p.inst t).sub s = (p.sub s.up).inst (t.sub s) := by
  rw [Form.inst, Form.inst, form_comp, form_comp]
  apply congrArg (fun a => p.sub a)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (lift_plug (s j) (t.sub s)).symm

theorem open_up (p : Form (n+1)) : (p.sub (Sub.shift n).up).inst (.var 0) = p := by
  rw [Form.inst,form_comp]
  have e : compose (Sub.plug (.var (0 : Fin (n+1)))) (Sub.shift n).up = ids := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e,form_id]

theorem succ_comp (s : Sub n m) :
    compose s.up (succSub n) = compose (succSub m) s.up := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (s j).lift = (s j).lift.sub (succSub m)
    rw [← term_shift, term_comp]
    exact (formAux (s j)).symm
where
  formAux (t : Term m) : t.sub (compose (succSub m) (Sub.shift m)) = t.sub (.shift m) := rfl

theorem peano_sub {p : Form n} (h : Peano p) (s : Sub n m) : Peano (p.sub s) := by
  cases h with
  | numeral j => exact .numeral j
  | nz x => exact .nz (x.sub s)
  | inj x y => exact .inj (x.sub s) (y.sub s)
  | add0 x => exact .add0 (x.sub s)
  | addS x y => exact .addS (x.sub s) (y.sub s)
  | mul0 x => exact .mul0 (x.sub s)
  | mulS x y => exact .mulS (x.sub s) (y.sub s)
  | pow0 x => exact .pow0 (x.sub s)
  | powS x y => exact .powS (x.sub s) (y.sub s)
  | ldef x y =>
    simpa only [Form.iff,Form.and,Form.ex,Form.sub,Term.sub,lift_sub,next, Sub.up,Fin.cases_zero] using
      (show Peano _ from Peano.ldef (x.sub s) (y.sub s))
  | induction p =>
    simp only [Form.sub, sub_inst, Term.sub, form_comp, succ_comp]
    simpa only [form_comp] using (Peano.induction (p.sub s.up))

theorem raised (Γ : Context n) (s : Sub n m) :
    (raiseCtx Γ).map (Form.sub s.up) = raiseCtx (Γ.map (Form.sub s)) := by
  simp [raiseCtx,List.map_map,Function.comp_def]

/-- Capture-avoiding simultaneous substitution is admissible even for
a derivation with open assumptions, including induction and eigenvariables. -/
theorem proof_sub {Γ : Context n} {p : Form n} (h : Proof Γ p) (s : Sub n m) :
    Proof (Γ.map (Form.sub s)) (p.sub s) := by
  induction h generalizing m with
  | hyp e => exact .hyp (List.mem_map.mpr ⟨_,e,rfl⟩)
  | base h => exact .base (peano_sub h s)
  | weak _ inc ih =>
    refine .weak (ih s) ?_
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,inc q hq,rfl⟩
  | intro _ ih => exact .intro (ih s)
  | mp _ _ ih jh => exact .mp (ih s) (jh s)
  | pair _ _ ih jh => exact .pair (ih s) (jh s)
  | fst _ ih => exact .fst (ih s)
  | snd _ ih => exact .snd (ih s)
  | reductio _ _ ih jh => exact .reductio (ih s) (jh s)
  | negI _ _ ih jh => exact .negI (ih s) (jh s)
  | gen _ ih => exact .gen ((raised _ s) ▸ ih s.up)
  | spec _ t ih =>
    rw [sub_inst]
    exact .spec (ih s) (t.sub s)
  | fresh _ ih =>
    rename_i k Δ q _
    let t : Sub k m := fun i => s i.succ
    have e : compose (.plug (s 0)) t.up = s := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact lift_plug (s j.succ) (s 0)
    have a : Proof (Δ.map (Form.sub t)) ((q.sub t.up).inst (s 0)) := .spec (ih t) (s 0)
    rw [Form.inst, form_comp, e] at a
    simpa only [raiseCtx, List.map_map, Function.comp_def, Form.lift, form_comp,
      show compose s (Sub.shift k) = t from rfl] using a
  | exI t _ ih =>
    apply Proof.exI (t.sub s)
    rw [← sub_inst]
    exact ih s
  | exE _ _ ih jh =>
    apply Proof.exE (ih s)
    simpa only [List.map_cons, raised, form_lift_sub] using jh s.up
  | refl t => exact .refl _
  | replace p _ _ ih jh =>
    rw [sub_inst]
    apply Proof.replace (p.sub s.up) (ih s)
    rw [← sub_inst]
    exact jh s

theorem wk {Γ : Context n} {p : Form n} (h : Proof Γ p) : Proof (raiseCtx Γ) p.lift :=
  proof_sub h (.shift n)
end LTF.A.Outer
