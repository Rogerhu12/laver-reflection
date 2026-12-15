import LTF.TOPQUOT.RawWorld
import LTF.DESCENT.Soundness
import LTF.TOP3.CommandFault
import LTF.TOP3.CommandZF

/-! Read the raw, unrepaired tape on one quotient table. The
substitution, instantiation and distribution tickets come with checked
formation, so their transfer is literal. Even the compiled Boolean
templates with unchecked arguments use the original truth cells. -/
namespace LTF.RULES.LongTrial.Table
open LTF.A.Model LTF.TOP3 LTF.I.References LTF.B.HeadCheck
open LTF.LA2.Checker (WF Cases)
open LTF.DESCENT.Code (arrow each)
open LTF.RULES.RawTree hiding one
open LTF.TOP3.Command (singleton)
variable {M : Type} [Ops M] [IsPA M] {a b c i d o q t p z : M}

theorem formed (h : Cases o q) : WF q := by
  cases h with
  | k _ _ wa wb => exact wfImpIntro wa (wfImpIntro wb wa)
  | s _ _ _ wa wb wc =>
    exact wfImpIntro (wfImpIntro wa (wfImpIntro wb wc))
      (wfImpIntro (wfImpIntro wa wb) (wfImpIntro wa wc))
  | contra _ _ wa wb =>
    exact wfImpIntro (wfImpIntro (wfNegIntro wb) (wfNegIntro wa)) (wfImpIntro wa wb)
  | inst x _ _ _ wa _ sub => exact wfImpIntro (wfAllIntro x wa) (substWF wa sub)
  | dist x _ _ wa wb _ =>
    exact wfImpIntro (wfAllIntro x (wfImpIntro wa wb)) (wfImpIntro wa (wfAllIntro x wb))
  | refl x => exact wfEqIntro x x
  | repl x y _ _ wa _ sub => exact wfImpIntro (wfEqIntro x y) (wfImpIntro wa (substWF wa sub))

variable (D : TOPQUOT.Table M)

def reads (c : M) := ∀ e, D.V (pair c e)

theorem via (wf : WF c) (h : D.raw.Valid c) : reads D c :=
  fun e => (D.transfer wf e).mp (h e)

theorem compiled (h : RawCatalogue.Built z c) : reads D c := by
  have ok := D.raw.compiled h
  cases h with
  | k a b =>
    intro e
    change D.V (pair (arrow a (arrow b a)) e)
    rw [D.imp,D.imp]
    exact fun r _ => r
  | s a b c =>
    intro e
    change D.V (pair (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))) e)
    simp only [D.imp]
    exact fun r f t => r t (f t)
  | contra a b =>
    intro e
    change D.V (pair (arrow (arrow (H6.Choice.negCode b) (H6.Choice.negCode a)) (arrow a b)) e)
    simp only [D.imp,D.neg]
    exact fun r t => Classical.byContradiction fun no => r no t
  | selfInst x _ wf => exact via D (wfImpIntro (wfAllIntro x wf) wf) ok
  | dist x _ _ wa wb _ =>
    exact via D (wfImpIntro (wfAllIntro x (wfImpIntro wa wb))
      (wfImpIntro wa (wfAllIntro x wb))) ok

theorem logical (ok : Checked t c) (hi : lt i (num 7))
    (eq : t = row q (one 0 (pair i a)) p) : reads D c := by
  let ρ := ext c (ext t (fun _ : Fin 6 => num 0))
  have pr := (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  obtain ⟨_,h|h⟩ := RawCatalogue.source ρ pr q p i a hi eq
  · have sign := LA2.Checker.splitLogical h
    exact via D (formed sign) (D.raw.direct sign)
  exact compiled D h

theorem rules (d : M) : Wire.Rules d (fun _ c => reads D c) where
  expressed := by
    unfold Definable₂ reads
    apply dp_all
    exact app₁ D.defined (dt_pair (dt_var 2) (dt_var 0))
  weaken := fun h _ => h
  mp := fun {n m a c} _ major minor e => (D.imp a c e).mp (major e) (minor e)
  gen := fun {n a} h i _ e => (D.all i a e).mpr (fun _ f _ => h f)

private theorem rowEq {x y r : M} (e : singleton q o = row x (one 0 y) r) : o = y := by
  have f := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact (pair_inj (pair_inj f).2).1

private theorem notDerived {x y z u r : M} {k : Nat} (ne : 0 ≠ k)
    (e : singleton q o = row x (three k y z u) r) : False := by
  have f := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact ne (num_inj.mp (pair_inj f).1)

def External (q o : M) :=
  (∃ z, o = one 7 z ∧ Runs B.Raw.zf (pair z q) (num 1)) ∨
  (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m q)

theorem first (ok : Checked (singleton q o) q) : reads D q ∨ External q o := by
  have tag : Head (singleton q o) :=
    checkedHead (ext (singleton q o) (ext q Fin.elim0)) (.var 0) (.var 1) ok
  have split (t : M) (current : Head t) (e : singleton q o = t) :
      reads D q ∨ External q o := by
    cases current with
    | logic _ _ _ _ h =>
      have eq := rowEq e
      rw [eq] at ok
      exact .inl (logical D ok h rfl)
    | zf _ _ z =>
      have eq := rowEq e
      rw [eq] at ok
      exact .inr (.inl ⟨z,eq,Command.ZF.source ok⟩)
    | scheme _ _ m =>
      have eq := rowEq e
      rw [eq] at ok
      exact .inr (.inr ⟨m,eq,Command.instanceRun ok⟩)
    | mp _ _ _ _ _ => exact (notDerived (k := 1) (by decide) e).elim
    | gen _ _ _ _ _ => exact (notDerived (k := 2) (by decide) e).elim
  exact split _ tag rfl

/-- Each failure is a single fixed row and assignment on the very
same table. This also fixes the internal embedding parameter before
any cutoff or length is requested. -/
theorem failed (proof : Checked d q) (bad : ¬ reads D q) :
    ∃ c o e, Wire.Occurs d c o ∧ Checked (singleton c o) c ∧
      External c o ∧ ¬ D.V (pair c e) := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine Wire.conclude (rules D d) ?_ proof
  intro c o hit ok
  rcases first D ok with yes|source
  · exact yes
  exact fun e => Classical.byContradiction fun no => none ⟨c,o,e,hit,ok,source,no⟩

#print axioms formed
#print axioms logical
#print axioms failed
end LTF.RULES.LongTrial.Table
