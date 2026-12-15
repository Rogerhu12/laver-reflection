import LTF.RULES.DistEntails
import LTF.RULES.DistLeafPolicy

/-! One common completion for every distribution instance with a fixed
internal WF antecedent. The binder and consequent range over the PA
model. A single definable policy assigns all relevant universal leaves;
Boolean entailment makes that policy closed under every required rule. -/
namespace LTF.RULES.DistCommon
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open DistEntails (Entails)

variable {M : Type} [Ops M] [IsPA M]
variable {a h e q : M}

def Scope (a q : M) := ∃ i d, q = atom 4 i d ∧ Absent i a

def Selected (a h e q : M) :=
  ∃ i d, q = atom 4 i d ∧ ∃ c,
    Free.Positive (names h) (chart selector) (atom 4 i c) e ∧ Entails a c d

private theorem scopeDef (a : M) : Definable (Scope a) := by
  let df := RawRec.runDef (M := M) B.Raw.free
  unfold Definable Scope Absent
  apply dp_ex
  apply dp_ex
  apply dp_and
  · unfold atom
    repeat' first
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
  · apply app₂ df
    · apply dt_pair <;> definable
    · exact dt_const _

private theorem selectedDef (a h e : M) : Definable (Selected a h e) := by
  unfold Definable Selected Entails Free.Laws negCode atom
  repeat' first
    | apply DistCode.positiveDef selector
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem selectedAt (i d : M) :
    Selected a h e (atom 4 i d) ↔
      ∃ c, Free.Positive (names h) (chart selector) (atom 4 i c) e ∧ Entails a c d := by
  constructor
  · rintro ⟨j,b,eq,c,positive,law⟩
    have args := pair_inj (pair_inj eq).2
    have tail := (pair_inj args.2).1
    rw [← args.1] at positive
    rw [← tail] at law
    exact ⟨c,positive,law⟩
  · rintro ⟨c,positive,law⟩
    exact ⟨i,d,rfl,c,positive,law⟩

theorem closes (i d : M) (selected : Selected a h e (atom 4 i (atom 3 a d))) :
    Selected a h e (atom 4 i d) := by
  obtain ⟨c,positive,law⟩ := (selectedAt i (atom 3 a d)).mp selected
  exact (selectedAt i d).mpr ⟨c,positive,DistEntails.peel law⟩

theorem containsPositive (scope : Scope a q)
    (positive : Free.Positive (names h) (chart selector) q e) : Selected a h e q := by
  obtain ⟨i,d,rfl,_⟩ := scope
  exact (selectedAt i d).mpr ⟨d,positive,DistEntails.reflexive a d⟩

theorem excludesNegative (wf : WF a)
    (positive : Free.Positive (names h) (chart selector) a e)
    (scope : Scope a q) (selected : Selected a h e q) :
    ¬ Free.Negative (names h) (chart selector) q e := by
  obtain ⟨i,d,rfl,fresh⟩ := scope
  obtain ⟨c,source,law⟩ := (selectedAt i d).mp selected
  intro negative
  obtain ⟨z,dz,_,v,next,bad⟩ := Free.selectorCounter negative
  have good := Free.positiveInstance source dz next
  have denied := DistEntails.transfer law good bad
  exact DistFresh.crossChange wf fresh next.1 positive denied

def prefixTable (k a : M) := S (add k (negCode a))

def Compatible (p s k e a t : M) :=
  Free.Compatible p s (prefixTable k a) e t ∧
  ∀ i d, Absent i a → lt (DistGeneral.code i a d) (prefixTable k a) →
    bit t (DistGeneral.code i a d)

private theorem fromFalse {p s k t : M}
    (compatible : Free.Compatible p s (prefixTable k a) e t)
    (no : ¬ bit t a) : Compatible p s k e a t := by
  refine ⟨compatible,?_⟩
  intro i d _ low
  have right : lt (atom 3 a (atom 4 i d)) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))) low
  exact (compatible.imp low).mpr fun _ =>
    (compatible.imp right).mpr fun yes => (no yes).elim

private theorem fromPolicy {p s k t : M}
    (compatible : Free.Compatible p s (prefixTable k a) e t)
    (policy : ∀ c, lt c (prefixTable k a) → Scope a c → (bit t c ↔ Selected a h e c)) :
    Compatible p s k e a t := by
  refine ⟨compatible,?_⟩
  intro i d fresh low
  have left : lt (atom 4 i (atom 3 a d)) (prefixTable k a) :=
    lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))) low
  have right : lt (atom 3 a (atom 4 i d)) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))) low
  have body : lt (atom 4 i d) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d)) right
  exact (compatible.imp low).mpr fun atLeft =>
    (compatible.imp right).mpr fun _ =>
      (policy _ body ⟨i,d,rfl,fresh⟩).mpr
        (closes i d ((policy _ left ⟨i,atom 3 a d,rfl,fresh⟩).mp atLeft))

theorem jointLater (wf : WF a) (k : M) :
    ∃ B, ∀ b, le B b → ∀ p s,
      Free.Mask (names h) (chart selector) b p s →
      ∃ t, Compatible p s k e a t := by
  by_cases positive : Free.Positive (names h) (chart selector) a e
  · obtain ⟨B,complete⟩ := DistLeafPolicy.completeLater
      (cut := prefixTable k a) (scopeDef a) (selectedDef a h e)
      (fun c ⟨i,d,eq,_⟩ => ⟨i,d,.inr (.inr eq)⟩)
      (fun c _ scope selected => excludesNegative wf positive scope selected)
      (fun c _ scope notSelected yes => notSelected (containsPositive scope yes))
    refine ⟨B,?_⟩
    intro b high p s mask
    obtain ⟨t,compatible,policy⟩ := complete b high p s mask
    exact ⟨t,fromPolicy compatible policy⟩
  · have possible : ¬ Free.Negative (names h) (chart selector) (negCode a) e :=
      fun no => positive (Free.positiveOfNeg no)
    obtain ⟨B,complete⟩ := DistConstraints.completeLater (q := k) possible
    refine ⟨B,?_⟩
    intro b high p s mask
    obtain ⟨t,compatible,yes⟩ := complete b high p s mask
    have low : lt (negCode a) (prefixTable k a) := lt_succ.mpr (le_add_left _ _)
    exact ⟨t,fromFalse compatible ((compatible.neg low).mp yes)⟩

theorem jointPreserve (wf : WF a)
    (positive : Free.Positive (names h) (chart selector) q e) :
    ∀ b, ∃ p s, Free.Mask (names h) (chart selector) b p s ∧
      (∃ t, Compatible p s q e a t) ∧
      ∀ t, Compatible p s q e a t → bit t q := by
  obtain ⟨B,complete⟩ := jointLater (h := h) (e := e) wf q
  intro b
  obtain ⟨p,s,mask,forced⟩ := positive (add b B)
  refine ⟨p,s,Free.weakenBound mask (le_add_right _ _),
    complete _ (le_add_left _ _) p s mask,?_⟩
  intro t compatible
  have low : lt q (prefixTable q a) := lt_succ.mpr (le_add_right _ _)
  exact (forced t (compatible.1.atCode low)).mpr trivial

#print axioms closes
#print axioms excludesNegative
#print axioms jointLater
#print axioms jointPreserve
end LTF.RULES.DistCommon
