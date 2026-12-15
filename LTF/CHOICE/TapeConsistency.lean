import LTF.CHOICE.TapeFresh

/-! A finite theory is coded by one formula.  Inconsistency is a
certificate for its negation in the original independent calculus. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}
open LTF.EXPORT.SchemeLogic

def Consistent (p : M) := WF p ∧ ¬ Built (notCode p)

theorem consistentDef : Definable (Consistent (M := M)) := by
  unfold Definable Consistent
  apply dp_and RULES.NormImages.wfDefined
  apply dp_not
  exact app₁ builtDefinable (dt_pair (dt_const (num 2))
    (dt_pair (dt_var 0) (dt_const (num 0))))

theorem negConsistent (w : WF p) (h : ¬ Built p) : Consistent (notCode p) :=
  ⟨wfNegIntro w,fun b => h (builtMP (Implies.dne (formed w)).2.2 b)⟩

theorem clash {Γ : List M} (wp : Formed p) (wq : Formed q)
    (pos : Local (p :: Γ) q) (neg : Local (p :: Γ) (notCode q)) :
    Local Γ (notCode p) := by
  let t := arrow p p
  have wt : Formed t := wp.arrow wp
  have old : Local (p :: Γ) (notCode t) := Local.explode wq wt.not neg pos
  have aug : Local (notCode (notCode p) :: Γ) p :=
    (Local.dne wp).app (.hyp wp.not.not) wp
  have step : Local (notCode (notCode p) :: Γ) (notCode t) :=
    (Local.weak _ (Local.discharge wp old)).app aug wt.not
  exact ((Local.contra wt wp.not).app (Local.discharge wp.not.not step)
    (wt.arrow wp.not)).app (Local.ident wp) wp.not

theorem noContradiction (h : Consistent p) (yes : Implies p q) (no : Implies p (notCode q)) :
    False := by
  have pos : Local [p] q :=
    (Local.leaf (yes.1.arrow yes.2.1) yes.2.2).app (.hyp yes.1) yes.2.1
  have neg : Local [p] (notCode q) :=
    (Local.leaf (no.1.arrow no.2.1) no.2.2).app (.hyp no.1) no.2.1
  exact h.2 (clash yes.1 yes.2.1 pos neg).closed

theorem contradiction (w : WF p) (h : Built p) (g : Built (notCode p)) (wq : WF q) :
    Built q :=
  (Local.explode (formed w) (formed wq) (Γ := [])
    (.leaf (formed w).not g) (.leaf (formed w) h)).closed

theorem wfAnd (h : WF p) (g : WF q) : WF (andCode p q) :=
  wfNegIntro (wfImpIntro h (wfNegIntro g))

theorem andLeft (a : Formed p) (b : Formed q) : Implies (andCode p q) p := by
  have step : Local [p,notCode p] (notCode q) :=
    Local.explode a b.not (.weak _ (.hyp a.not)) (.hyp a)
  have h : Implies (notCode p) (arrow p (notCode q)) :=
    ⟨a.not,a.arrow b.not,(Local.discharge a.not (Local.discharge a step)).closed⟩
  exact h.neg.trans (Implies.dne a)

theorem andRight (a : Formed p) (b : Formed q) : Implies (andCode p q) q := by
  have h : Implies (notCode q) (arrow p (notCode q)) :=
    ⟨b.not,a.arrow b.not,builtK b.not a⟩
  exact h.neg.trans (Implies.dne b)

theorem combine {Γ : List M} (a : Local Γ p) (b : Local Γ q) :
    Local Γ (andCode p q) := by
  have pos : Local (arrow p (notCode q) :: Γ) q := .weak _ b
  have neg : Local (arrow p (notCode q) :: Γ) (notCode q) :=
    (Local.hyp (a.form.arrow b.form.not)).app (.weak _ a) b.form.not
  exact clash (a.form.arrow b.form.not) b.form pos neg

theorem chooseFalse (h : Consistent p) (w : WF q) (miss : ¬ Implies p q) :
    Consistent (andCode p (notCode q)) := by
  have a := formed h.1
  have b := formed w
  refine ⟨wfAnd h.1 (wfNegIntro w),?_⟩
  intro no
  have dn : Implies p (notCode (notCode q)) :=
    ⟨a,b.not.not,builtMP (Implies.dne (a.arrow b.not.not)).2.2 no⟩
  exact miss (dn.trans (Implies.dne b))

theorem chooseTrue (h : Consistent p) (w : WF q)
    (miss : ¬ Consistent (andCode p q)) : Implies p (notCode q) := by
  have a := formed h.1
  have b := formed w
  apply Classical.byContradiction
  intro bad
  exact miss ⟨wfAnd h.1 w,fun no =>
    bad ⟨a,b.not,builtMP (Implies.dne (a.arrow b.not)).2.2 no⟩⟩

theorem branch (h : Consistent p) (w : WF q) :
    Consistent (andCode p q) ∨ Consistent (andCode p (notCode q)) := by
  by_cases yes : Consistent (andCode p q)
  · exact .inl yes
  exact .inr (chooseFalse h w (fun pos => noContradiction h pos (chooseTrue h w yes)))

#print axioms contradiction
#print axioms branch
end LTF.CHOICE.Henkin
