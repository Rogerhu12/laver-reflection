import LTF.RULES.DistCode
import LTF.H6.Coherence

/-! Simultaneous truth values for a definable family of leaves. The
source bound excludes precisely the old assertions incompatible with
the requested values, and one prefix induction constructs the table. -/
namespace LTF.RULES.DistLeafPolicy
open LTF.A.Model LTF.H6
open LTF.H6.Free
open Tower (names selector)
open Choice (chart)

variable {M : Type} [Ops M] [IsPA M]
variable {F T : M → Prop} {h e cut : M}

def Allowed (F T : M → Prop) (h e cut c b : M) :=
  lt c cut → F c → ∀ p s, Mask (names h) (chart selector) b p s →
    (mark p c e → T c) ∧ (mark s c e → ¬ T c)

private theorem allowedDef (df : Definable F) (dt : Definable T) (h e cut : M) :
    Definable₂ (Allowed F T h e cut) := by
  unfold Definable₂ Allowed
  repeat' first
    | apply app₁ df
    | apply app₁ dt
    | apply DistCode.maskDef selector
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem allowedLater (df : Definable F) (dt : Definable T)
    (yes : ∀ c, lt c cut → F c → T c →
      ¬ Negative (names h) (chart selector) c e)
    (no : ∀ c, lt c cut → F c → ¬ T c →
      ¬ Positive (names h) (chart selector) c e) :
    ∃ B, ∀ b, le B b → ∀ c, lt c cut → F c → ∀ p s,
      Mask (names h) (chart selector) b p s →
      (mark p c e → T c) ∧ (mark s c e → ¬ T c) := by
  have every (c : M) : Cutoff.Large (Allowed F T h e cut c) := by
    by_cases needed : lt c cut ∧ F c
    · by_cases value : T c
      · obtain ⟨B,blocked⟩ := Classical.not_forall.mp (yes c needed.1 needed.2 value)
        refine ⟨B,?_⟩
        intro b high _ _ p s mask
        exact ⟨fun _ => value,fun hit _ =>
          blocked ⟨p,s,weakenBound mask (.inl high),byNegative hit⟩⟩
      · obtain ⟨B,blocked⟩ := Classical.not_forall.mp (no c needed.1 needed.2 value)
        refine ⟨B,?_⟩
        intro b high _ _ p s mask
        exact ⟨fun hit =>
          (blocked ⟨p,s,weakenBound mask (.inl high),byPositive hit⟩).elim,fun _ => value⟩
    · exact ⟨num 0,fun _ _ low scope => (needed ⟨low,scope⟩).elim⟩
  obtain ⟨B,bound⟩ := Cutoff.collect cut (Allowed F T h e cut)
    (allowedDef df dt h e cut) every
  exact ⟨S B,fun b hb c hc => bound b (lt_of_lt_of_le (lt_succ_self B) hb) c hc hc⟩

theorem assign (df : Definable F) (dt : Definable T)
    (leaf : ∀ c, F c → Leaf c) {b p s : M}
    (mask : Mask (names h) (chart selector) b p s)
    (allowed : ∀ c, lt c cut → F c →
      (mark p c e → T c) ∧ (mark s c e → ¬ T c)) :
    ∃ t, Compatible p s cut e t ∧ ∀ c, lt c cut → F c → (bit t c ↔ T c) := by
  let R := fun k => le k cut → ∃ t, Compatible p s k e t ∧
    ∀ c, lt c k → F c → (bit t c ↔ T c)
  have dp : Definable R := by
    unfold Definable R le Compatible Laws Choice.negCode Diagonal.atom
    repeat' first
      | apply app₁ df
      | apply app₁ dt
      | apply dp_mark
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
      | apply dp_ex
  suffices done : R cut from done (le_refl _)
  apply induction_on cut dp
  · intro _
    exact ⟨num 0,⟨fun c low => (not_lt_zero c low).elim,
      fun c low => (not_lt_zero c low).elim⟩,fun c low => (not_lt_zero c low).elim⟩
  · intro k ih bound
    have small : lt k cut := lt_of_lt_of_le (lt_succ_self k) bound
    obtain ⟨t,compatible,keep⟩ := ih (.inl small)
    have choice : ∃ P : Prop, Legal p s k e t P ∧ (F k → (P ↔ T k)) := by
      by_cases selected : F k
      · have rule := allowed k small selected
        exact ⟨T k,leafLegal (leaf k selected) rule.1 rule.2,fun _ => Iff.rfl⟩
      · obtain ⟨P,law⟩ := chooseBit (fun hit => mask.leaf k e hit) (separate mask k e) t
        exact ⟨P,law,fun selected' => (selected selected').elim⟩
    obtain ⟨P,law,value⟩ := choice
    obtain ⟨u,next,old,top⟩ := advance compatible law
    refine ⟨u,next,?_⟩
    intro c low scope
    rcases lt_succ.mp low with low | eq
    · exact (old c low).symm.trans (keep c low scope)
    · subst c
      exact top.trans (value scope)

theorem completeLater (df : Definable F) (dt : Definable T)
    (leaf : ∀ c, F c → Leaf c)
    (yes : ∀ c, lt c cut → F c → T c →
      ¬ Negative (names h) (chart selector) c e)
    (no : ∀ c, lt c cut → F c → ¬ T c →
      ¬ Positive (names h) (chart selector) c e) :
    ∃ B, ∀ b, le B b → ∀ p s, Mask (names h) (chart selector) b p s →
      ∃ t, Compatible p s cut e t ∧
        ∀ c, lt c cut → F c → (bit t c ↔ T c) := by
  obtain ⟨B,allowed⟩ := allowedLater df dt yes no
  exact ⟨B,fun b high p s mask =>
    assign df dt leaf mask (fun c low scope => allowed b high c low scope p s mask)⟩

#print axioms allowedLater
#print axioms assign
#print axioms completeLater
end LTF.RULES.DistLeafPolicy
