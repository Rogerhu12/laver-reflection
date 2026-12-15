import LTF.RULES.DistGeneral
import LTF.RULES.DistLeafFamily
import LTF.H6.FreeInversion

/-! Joint recovery for every fresh identity-distribution instance of
an arbitrary internal WF formula. Both branches construct one common
table for all internal binders in the requested prefixTable. -/
namespace LTF.RULES.DistIdentity
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)

variable {M : Type} [Ops M] [IsPA M]
variable {h a e q : M}

def Heads (a c : M) := ∃ i, c = atom 4 i a ∧ Absent i a

private theorem headsDef (a : M) : Definable (Heads a) := by
  let df := RawRec.runDef (M := M) B.Raw.free
  unfold Definable Heads Absent
  apply dp_ex
  apply dp_and
  · unfold atom
    repeat' first
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_eq
  · apply app₂ df
    · apply dt_pair <;> definable
    · exact dt_const _

theorem headsPossible (wf : WF a)
    (positive : Free.Positive (names h) (chart selector) a e) {c : M} (head : Heads a c) :
    ¬ Free.Negative (names h) (chart selector) c e := by
  obtain ⟨i,rfl,fresh⟩ := head
  intro no
  obtain ⟨z,_,_,v,next,bad⟩ := Free.selectorCounter no
  exact DistFresh.crossChange wf fresh next.1 positive bad

def prefixTable (k a : M) := S (add k (negCode a))

def Compatible (p s k e a t : M) :=
  Free.Compatible p s (prefixTable k a) e t ∧
  ∀ i, Absent i a → lt (DistGeneral.code i a a) (prefixTable k a) →
    bit t (DistGeneral.code i a a)

private theorem fromFalse {p s k t : M}
    (compatible : Free.Compatible p s (prefixTable k a) e t)
    (no : ¬ bit t a) : Compatible p s k e a t := by
  refine ⟨compatible,?_⟩
  intro i _ low
  have right : lt (atom 3 a (atom 4 i a)) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a a)) (atom 3 a (atom 4 i a))) low
  exact (compatible.imp low).mpr fun _ =>
    (compatible.imp right).mpr fun yes => (no yes).elim

private theorem fromHeads {p s k t : M}
    (compatible : Free.Compatible p s (prefixTable k a) e t)
    (heads : ∀ c, lt c (prefixTable k a) → Heads a c → bit t c) :
    Compatible p s k e a t := by
  refine ⟨compatible,?_⟩
  intro i fresh low
  have right : lt (atom 3 a (atom 4 i a)) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a a)) (atom 3 a (atom 4 i a))) low
  have small : lt (atom 4 i a) (prefixTable k a) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i a)) right
  exact (compatible.imp low).mpr fun _ =>
    (compatible.imp right).mpr fun _ => heads _ small ⟨i,rfl,fresh⟩

theorem jointLater (wf : WF a) (k : M) :
    ∃ B, ∀ b, le B b → ∀ p s,
      Free.Mask (names h) (chart selector) b p s →
      ∃ t, Compatible p s k e a t := by
  by_cases positive : Free.Positive (names h) (chart selector) a e
  · obtain ⟨B,complete⟩ := DistLeafFamily.completeLater
      (cut := prefixTable k a) (headsDef a)
      (fun c ⟨i,eq,_⟩ => ⟨i,a,.inr (.inr eq)⟩)
      (fun c _ fresh => headsPossible wf positive fresh)
    refine ⟨B,?_⟩
    intro b high p s mask
    obtain ⟨t,compatible,heads⟩ := complete b high p s mask
    exact ⟨t,fromHeads compatible heads⟩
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

#print axioms headsPossible
#print axioms jointLater
#print axioms jointPreserve
end LTF.RULES.DistIdentity
