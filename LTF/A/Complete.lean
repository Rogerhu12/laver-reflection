import LTF.A.Numerals

/-! Δ₀(exp) completeness at closed arguments, in the shared PA.
No rule reflecting arbitrary standard truth is used. -/
namespace LTF.A.Outer
open Laver.Arith
variable {n : Nat} {Γ : Context n} {p q r : Form n}

theorem explode (h : Proof Γ p) (k : Proof Γ (.neg p)) : Proof Γ q :=
  .reductio (h.more _) (k.more _)

theorem byEq (p : Form (n+1)) (t : Term n)
    (h : Proof Γ (p.inst t)) :
    Proof (Form.eq (.var 0) t.lift :: raiseCtx Γ) p := by
  have a := wk h
  rw [Form.lift, sub_inst, term_shift] at a
  have b := Proof.replace (p.sub (Sub.shift n).up)
    (symm (Proof.here (.eq (.var 0) t.lift) _)) (a.more _)
  rwa [open_up] at b

theorem enumerate (p : Form (n+1)) (k : Nat)
    (h : ∀ i, i < k → Proof Γ (p.inst (.num i))) :
    Proof (Form.lt (.var 0) (.num k) :: raiseCtx Γ) p := by
  induction k with
  | zero => exact explode (.here _ _) (ltZ _)
  | succ k ih =>
    have e := ltCong (.refl _) (.base (.numeral k))
      (Proof.here (.lt (.var 0) (.num (k+1))) (raiseCtx Γ))
    apply ltSplit e
    · exact .weak (ih fun i hi => h i (by omega)) (by simp; grind)
    · exact .weak (byEq p (.num k) (h k (by omega))) (by simp [Term.lift]; grind)

theorem boundedAll (p : Form (n+1)) (t : Term n) (k : Nat)
    (e : Proof Γ (.eq t (.num k))) (h : ∀ i, i < k → Proof Γ (p.inst (.num i))) :
    Proof Γ (.all (.imp (.lt (.var 0) t.lift) p)) := by
  apply Proof.gen
  apply Proof.intro
  have ew : Proof (raiseCtx Γ) (.eq t.lift (.num k)) := by
    simpa only [Form.lift, Form.sub, term_shift, Term.sub] using wk e
  exact ((Proof.intro (enumerate p k h)).more _).mp (ltCong (.refl _) (ew.more _) (.here _ _))

theorem boundedEx (p : Form (n+1)) (t u : Term n)
    (a : Proof Γ (.lt u t)) (b : Proof Γ (p.inst u)) :
    Proof Γ (.ex (.and (.lt (.var 0) t.lift) p)) := by
  apply Proof.exI u
  simp only [Form.inst, Form.and, Form.sub, Term.sub, lift_plug]
  exact .pair a b

theorem notEx (p : Form (n+1)) (t : Term n) (k : Nat)
    (e : Proof Γ (.eq t (.num k))) (h : ∀ i, i < k → Proof Γ (.neg (p.inst (.num i)))) :
    Proof Γ (.neg (.ex (.and (.lt (.var 0) t.lift) p))) := by
  have a := (boundedAll p.neg t k e h).fresh
  have b : Proof Γ (.all (.neg (.and (.lt (.var 0) t.lift) p))) :=
    .gen (.negI (.snd (.here _ _)) ((a.more _).mp (.fst (.here _ _))))
  exact .negI (b.more _) (.here _ _)

theorem notAll (p : Form (n+1)) (t u : Term n)
    (a : Proof Γ (.lt u t)) (b : Proof Γ (.neg (p.inst u))) :
    Proof Γ (.neg (.all (.imp (.lt (.var 0) t.lift) p))) := by
  have d := (Proof.here (.all (.imp (.lt (.var 0) t.lift) p)) Γ).spec u
  simp only [Form.inst, Form.sub, Term.sub, lift_plug] at d
  exact .negI (d.mp (a.more _)) (b.more _)

def Verified (p : Form 0) : Prop :=
  (p.eval empty → PA p) ∧ (¬p.eval empty → PA p.neg)

namespace Verified
variable {P Q : Form 0}

theorem eq (s t : Term 0) : Verified (.eq s t) := by
  constructor <;> rw [Form.eval] <;> intro h
  · have a := norm (Γ := []) s
    rw [h] at a
    exact trans a (symm (norm t))
  · exact .negI (trans (symm (norm s)) (trans (.here _ _) (norm t))) (neNum h)

theorem lt (s t : Term 0) : Verified (.lt s t) := by
  constructor <;> rw [Form.eval] <;> intro h
  · exact ltCong (symm (norm s)) (symm (norm t)) (ltNum h)
  · exact .negI (ltCong (norm s) (norm t) (.here _ _)) (nltNum h)

theorem conj (a : Verified P) (b : Verified Q) : Verified (.and P Q) := by
  constructor <;> rw [Form.eval_and] <;> intro h
  · exact .pair (a.1 h.1) (b.1 h.2)
  · by_cases hp : P.eval empty
    · exact .negI (.snd (.here _ _)) ((b.2 (fun hq => h ⟨hp,hq⟩)).more _)
    · exact .negI (.fst (.here _ _)) ((a.2 hp).more _)

theorem neg (a : Verified P) : Verified (.neg P) := by
  constructor <;> rw [Form.eval] <;> intro h
  · exact a.2 h
  · exact .negI ((a.1 (Classical.byContradiction h)).more _) (.here _ _)

theorem imp (a : Verified P) (b : Verified Q) : Verified (.imp P Q) := by
  constructor <;> rw [Form.eval] <;> intro h
  · by_cases hp : P.eval empty
    · exact .intro ((b.1 (h hp)).more _)
    · exact .intro (explode (.here _ _) ((a.2 hp).more _))
  · have hp : P.eval empty := Classical.byContradiction (fun hn => h (fun e => (hn e).elim))
    have hq : ¬Q.eval empty := fun e => h (fun _ => e)
    exact .negI ((Proof.here _ _).mp ((a.1 hp).more _)) ((b.2 hq).more _)

theorem all (t : Term 0) (p : Form 1) (a : ∀ i, Verified (p.inst (.num i))) :
    Verified (.all (.imp (.lt (.var 0) t.lift) p)) := by
  have he : (Form.all (.imp (.lt (.var 0) t.lift) p)).eval empty ↔
      ∀ i, i < t.eval empty → p.eval (push i empty) := by
    simp [Form.eval,Term.eval]; rfl
  constructor <;> rw [he] <;> intro h
  · exact boundedAll p t _ (norm t) fun i hi =>
      (a i).1 ((Form.eval_inst ..).mpr (h i hi))
  · have ex : ∃ i, i < t.eval empty ∧ ¬p.eval (push i empty) := by
      apply Classical.byContradiction
      exact fun hh => h fun i hi => Classical.byContradiction (fun hn => hh ⟨i,hi,hn⟩)
    obtain ⟨i,hi,hn⟩ := ex
    exact notAll p t (.num i)
      (ltCong (.refl _) (symm (norm t)) (ltNum hi))
      ((a i).2 (fun e => hn ((Form.eval_inst ..).mp e)))

theorem ex (t : Term 0) (p : Form 1) (a : ∀ i, Verified (p.inst (.num i))) :
    Verified (.ex (.and (.lt (.var 0) t.lift) p)) := by
  have he : (Form.ex (.and (.lt (.var 0) t.lift) p)).eval empty ↔
      ∃ i, i < t.eval empty ∧ p.eval (push i empty) := by
    simp [Form.eval_ex,Form.eval_and,Form.eval,Term.eval]; rfl
  constructor <;> rw [he]
  · rintro ⟨i,hi,hp⟩
    exact boundedEx p t (.num i)
      (ltCong (.refl _) (symm (norm t)) (ltNum hi))
      ((a i).1 ((Form.eval_inst ..).mpr hp))
  · intro h
    exact notEx p t _ (norm t) fun i hi =>
      (a i).2 (fun e => h ⟨i,hi,(Form.eval_inst ..).mp e⟩)
end Verified

theorem verify (b : BForm n) (s : Sub n 0) : Verified (b.toForm.sub s) := by
  induction b with
  | neg _ a => exact (a s).neg
  | eq => exact Verified.eq _ _
  | lt => exact Verified.lt _ _
  | imp _ _ a b => exact (a s).imp (b s)
  | and _ _ a b => exact (a s).conj (b s)
  | all t p ih =>
    change Verified (.all (.imp (.lt (.var 0) (t.lift.sub s.up)) (p.toForm.sub s.up)))
    rw [lift_sub]
    apply Verified.all
    intro i
    rw [Form.inst, form_comp]
    apply ih
  | ex t p ih =>
    change Verified (.ex (.and (.lt (.var 0) (t.lift.sub s.up)) (p.toForm.sub s.up)))
    rw [lift_sub]
    apply Verified.ex
    intro i
    rw [Form.inst, form_comp]
    apply ih

theorem complete (b : BForm n) (s : Sub n 0) (h : b.eval (s.pull empty)) :
    PA (b.toForm.sub s) :=
  (verify b s).1 ((Form.eval_sub ..).mpr ((BForm.toForm_correct ..).mpr h))

theorem closed_iff (b : BForm 0) : PA b.toForm ↔ b.eval empty := by
  constructor
  · intro h
    exact (BForm.toForm_correct ..).mp (h.sound empty (by simp [Holds]))
  · intro h
    have v := verify b ids
    rw [form_id] at v
    exact v.1 ((BForm.toForm_correct ..).mpr h)
end LTF.A.Outer
