import LTF.RULES.CodeMap

/-! Pull back a common image table, with a fixed positive-mark choice
for leaves outside the synchronized family. -/
namespace LTF.RULES.CodeMap
open LTF.A.Model LTF.H6
open LTF.H6.Free
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop} {F : M → Prop} {p s e t n k : M}

theorem pullCanonical
    (defined : Definable₂ R) (family : Definable F) (map : Morphism R)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a d, F (atom 3 a d) → F a ∧ F d)
    (leaf : ∀ a, mark p a e ∨ mark s a e → Leaf a)
    (separate : ∀ a, lt a n → mark p a e → ¬ mark s a e)
    (bound : ∀ a d, lt a n → F a → R a d → lt d k)
    (target : Laws k t)
    (asserted : ∀ a d, lt a n → F a → Leaf a → R a d →
      (mark p a e → bit t d) ∧ (mark s a e → ¬ bit t d)) :
    ∃ w, Compatible p s n e w ∧
      (∀ a d, lt a n → F a → R a d → (bit w a ↔ bit t d)) ∧
      ∀ a, lt a n → ¬ F a → Leaf a → (bit w a ↔ mark p a e) := by
  let P := fun q => le q n → ∃ w, Compatible p s q e w ∧
    (∀ a d, lt a q → F a → R a d → (bit w a ↔ bit t d)) ∧
      ∀ a, lt a q → ¬ F a → Leaf a → (bit w a ↔ mark p a e)
  have dp : Definable P := by
    unfold Definable P le Compatible Laws Leaf negCode atom
    repeat' first
      | apply app₁ family
      | apply app₂ defined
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
  suffices P n from this (le_refl _)
  apply induction_on n dp
  · intro _
    exact ⟨num 0,⟨fun a h => (not_lt_zero a h).elim,
      fun a h => (not_lt_zero a h).elim⟩,
      (fun a _ h => (not_lt_zero a h).elim),fun a h => (not_lt_zero a h).elim⟩
  · intro q ih limit
    have qn : lt q n := lt_of_lt_of_le (lt_succ_self q) limit
    obtain ⟨w,cw,reads,oldPlain⟩ := ih (.inl qn)
    have choice : ∃ Q : Prop, Legal p s q e w Q ∧
        (F q → ∀ d, R q d → (Q ↔ bit t d)) ∧
        (¬ F q → Leaf q → (Q ↔ mark p q e)) := by
      by_cases fq : F q
      · obtain ⟨d,run⟩ := map.total q
        refine ⟨bit t d,?_,?_,fun no _ => (no fq).elim⟩
        · refine ⟨?_,?_,?_,?_⟩
          · intro a eq
            have root : R (negCode a) d := eq ▸ run
            obtain ⟨c,rfl,child⟩ := map.negative root
            have small : lt a q := by rw [eq]; exact Choice.negSmall a
            exact ((target _ (bound q _ qn fq run) c).1 rfl).trans
              (not_congr (reads a c small (underNeg a (eq ▸ fq)) child).symm)
          · intro a b eq
            have root : R (atom 3 a b) d := eq ▸ run
            obtain ⟨c,z,rfl,left,right⟩ := map.implication root
            have sa : lt a q := by rw [eq]; exact Choice.leftSmall 3 a b
            have sb : lt b q := by rw [eq]; exact Choice.rightSmall 3 a b
            have children := underImp a b (eq ▸ fq)
            exact ((target _ (bound q _ qn fq run) c).2 z rfl).trans
              (imp_congr (reads a c sa children.1 left).symm
                (reads b z sb children.2 right).symm)
          · intro hit
            exact (asserted q d qn fq (leaf q (.inl hit)) run).1 hit
          · intro hit
            exact (asserted q d qn fq (leaf q (.inr hit)) run).2 hit
        · intro _ c child
          rw [map.unique run child]
      · by_cases lq : Leaf q
        · exact ⟨mark p q e,leafLegal lq id (fun no yes => separate q qn yes no),
            fun yes => (fq yes).elim,fun _ _ => Iff.rfl⟩
        · obtain ⟨Q,law⟩ := chooseBit (leaf q) (separate q qn) w
          exact ⟨Q,law,fun yes => (fq yes).elim,fun _ yes => (lq yes).elim⟩
    obtain ⟨Q,law,mapped,plain⟩ := choice
    obtain ⟨v,cv,keep,top⟩ := advance cw law
    refine ⟨v,cv,?_,?_⟩
    · intro a d small fa run
      rcases lt_succ.mp small with low | eq
      · exact (keep a low).symm.trans (reads a d low fa run)
      · subst a
        exact top.trans (mapped fa d run)
    · intro a small na la
      rcases lt_succ.mp small with low | eq
      · exact (keep a low).symm.trans (oldPlain a low na la)
      · subst a
        exact top.trans (plain na la)

#print axioms pullCanonical
end LTF.RULES.CodeMap
