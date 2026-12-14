import LTF.RULES.RawSubst
import LTF.H6.Coherence

/-! Boolean completions pulled back along a definable internal code map.
The map may identify different source codes; consistency of the image
decisions belongs to the construction of the target completion. -/
namespace LTF.RULES.CodeMap
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
open LTF.H6.Free
variable {M : Type} [Ops M] [IsPA M]

structure Morphism (R : M → M → Prop) : Prop where
  total : ∀ a, ∃ d, R a d
  unique : ∀ {a c d}, R a c → R a d → c = d
  negative : ∀ {a d}, R (negCode a) d → ∃ c, d = negCode c ∧ R a c
  implication : ∀ {a b d}, R (atom 3 a b) d →
    ∃ c q, d = atom 3 c q ∧ R a c ∧ R b q

variable {R : M → M → Prop} {p s e t n k : M}

/-- Every internally finite source prefix has a common output bound. -/
theorem bounded (defined : Definable₂ R) (map : Morphism R) (n : M) :
    ∃ k, ∀ a d, lt a n → R a d → lt d k := by
  let P := fun n => ∃ k, ∀ a d, lt a n → R a d → lt d k
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_lt <;> apply dt_var
    apply dp_imp
    · apply app₂ defined <;> apply dt_var
    apply dp_lt <;> apply dt_var
  apply induction_on n dp
  · exact ⟨num 0,fun a _ h _ => (not_lt_zero a h).elim⟩
  · intro n ih
    obtain ⟨k,old⟩ := ih
    obtain ⟨d,hd⟩ := map.total n
    refine ⟨S (add k d),?_⟩
    intro a c small hc
    rcases lt_succ.mp small with lower | eq
    · exact lt_trans (lt_of_lt_of_le (old a c lower hc) (le_add_right k d))
        (lt_succ_self _)
    · subst a
      rw [map.unique hc hd]
      have le : le d (add k d) := by
        rw [add_comm]
        exact le_add_right d k
      exact lt_of_le_of_lt le (lt_succ_self _)

/-- All source bits are read from the target table. In particular,
different source leaves with the same image receive the same bit. -/
theorem pull (defined : Definable₂ R) (map : Morphism R)
    (leaf : ∀ a, mark p a e ∨ mark s a e → Leaf a)
    (bound : ∀ a d, lt a n → R a d → lt d k)
    (target : Laws k t)
    (asserted : ∀ a d, lt a n → Leaf a → R a d →
      (mark p a e → bit t d) ∧ (mark s a e → ¬ bit t d)) :
    ∃ w, Compatible p s n e w ∧
      ∀ a d, lt a n → R a d → (bit w a ↔ bit t d) := by
  let P := fun a => ∃ d, R a d ∧ bit t d
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_and
    · apply app₂ defined <;> apply dt_var
    · apply dp_bit
      · apply dt_const
      · apply dt_var
  obtain ⟨w,_,hw⟩ := comprehension dp n
  have reads (a d : M) (small : lt a n) (run : R a d) : bit w a ↔ bit t d := by
    rw [hw a small]
    constructor
    · rintro ⟨q,hq,hbit⟩
      rwa [map.unique hq run] at hbit
    · intro h
      exact ⟨d,run,h⟩
  refine ⟨w,⟨?_,?_⟩,reads⟩
  · intro a ha i
    constructor
    · intro eq
      subst a
      obtain ⟨d,run⟩ := map.total (negCode i)
      obtain ⟨c,rfl,child⟩ := map.negative run
      exact (reads _ _ ha run).trans
        (((target _ (bound _ _ ha run) c).1 rfl).trans
          (not_congr (reads i c (lt_trans (Choice.negSmall i) ha) child).symm))
    · intro j eq
      subst a
      obtain ⟨d,run⟩ := map.total (atom 3 i j)
      obtain ⟨c,q,rfl,left,right⟩ := map.implication run
      exact (reads _ _ ha run).trans
        (((target _ (bound _ _ ha run) c).2 q rfl).trans
          (imp_congr (reads i c (lt_trans (Choice.leftSmall 3 i j) ha) left).symm
            (reads j q (lt_trans (Choice.rightSmall 3 i j) ha) right).symm))
  · intro a ha
    obtain ⟨d,run⟩ := map.total a
    constructor
    · intro hit
      exact (reads a d ha run).mpr ((asserted a d ha (leaf a (.inl hit)) run).1 hit)
    · intro hit bitAt
      exact (asserted a d ha (leaf a (.inr hit)) run).2 hit
        ((reads a d ha run).mp bitAt)

/-- A family closed under Boolean children can be synchronized while
the other source codes retain independent Boolean completions. -/
theorem pullFamily {F : M → Prop}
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
      ∀ a d, lt a n → F a → R a d → (bit w a ↔ bit t d) := by
  let P := fun q => le q n → ∃ w, Compatible p s q e w ∧
    ∀ a d, lt a q → F a → R a d → (bit w a ↔ bit t d)
  have dp : Definable P := by
    unfold Definable P le Compatible Laws negCode atom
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
      fun a h => (not_lt_zero a h).elim⟩,fun a _ h => (not_lt_zero a h).elim⟩
  · intro q ih limit
    have qn : lt q n := lt_of_lt_of_le (lt_succ_self q) limit
    obtain ⟨w,cw,reads⟩ := ih (.inl qn)
    by_cases fq : F q
    · obtain ⟨d,run⟩ := map.total q
      have law : Legal p s q e w (bit t d) := by
        refine ⟨?_,?_,?_,?_⟩
        · intro a eq
          have root : R (negCode a) d := eq ▸ run
          obtain ⟨c,rfl,child⟩ := map.negative root
          have small : lt a q := by rw [eq]; exact Choice.negSmall a
          have fa : F a := underNeg a (eq ▸ fq)
          exact ((target _ (bound q _ qn fq run) c).1 rfl).trans
            (not_congr (reads a c small fa child).symm)
        · intro a b eq
          have root : R (atom 3 a b) d := eq ▸ run
          obtain ⟨c,z,rfl,left,right⟩ := map.implication root
          have sa : lt a q := by rw [eq]; exact Choice.leftSmall 3 a b
          have sb : lt b q := by rw [eq]; exact Choice.rightSmall 3 a b
          have children : F a ∧ F b := underImp a b (eq ▸ fq)
          exact ((target _ (bound q _ qn fq run) c).2 z rfl).trans
            (imp_congr (reads a c sa children.1 left).symm
              (reads b z sb children.2 right).symm)
        · intro hit
          exact (asserted q d qn fq (leaf q (.inl hit)) run).1 hit
        · intro hit
          exact (asserted q d qn fq (leaf q (.inr hit)) run).2 hit
      obtain ⟨u,cu,keep,top⟩ := advance cw law
      refine ⟨u,cu,?_⟩
      intro a c small fa child
      rcases lt_succ.mp small with low | eq
      · exact (keep a low).symm.trans (reads a c low fa child)
      · subst a
        rwa [map.unique run child] at top
    · obtain ⟨Q,law⟩ := chooseBit (leaf q) (separate q qn) w
      obtain ⟨u,cu,keep,_⟩ := advance cw law
      refine ⟨u,cu,?_⟩
      intro a c small fa child
      rcases lt_succ.mp small with low | eq
      · exact (keep a low).symm.trans (reads a c low fa child)
      · subst a
        exact (fq fa).elim

theorem substDefined (x y : M) : Definable₂ (LTF.LA2.Checker.Subst x y) := by
  unfold Definable₂ LTF.LA2.Checker.Subst
  apply app₂ (RawRec.runDef (M := M) B.Raw.subst)
  · apply dt_pair
    · apply dt_const
    · apply dt_pair
      · apply dt_const
      · apply dt_var
  · apply dt_var

def substMorphism (x y : M) : Morphism (LTF.LA2.Checker.Subst x y) where
  total a := RawRun.total B.Raw.subst (pair x (pair y a))
  unique h g := RawRun.unique h g
  negative h := by
    obtain ⟨c,run,eq⟩ := RawTree.substNeg h
    exact ⟨c,eq,run⟩
  implication h := by
    obtain ⟨c,q,left,right,eq⟩ := RawTree.substImp h
    exact ⟨c,q,eq,left,right⟩

theorem substLeaf {x y a d : M} (run : LTF.LA2.Checker.Subst x y a d)
    (leaf : Leaf a) : Leaf d := by
  obtain ⟨i,j,eq | eq | eq⟩ := leaf
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := RawTree.substEq run
    exact ⟨u,v,.inl rfl⟩
  · subst a
    obtain ⟨u,v,_,_,rfl⟩ := RawTree.substMem run
    exact ⟨u,v,.inr (.inl rfl)⟩
  · subst a
    rcases RawTree.substAll run with ⟨_,rfl⟩ | ⟨_,u,_,rfl⟩
    · exact ⟨i,j,.inr (.inr rfl)⟩
    · exact ⟨i,u,.inr (.inr rfl)⟩

theorem normDefined (u e : M) : Definable₂ (Norm.Graph u e) := by
  unfold Definable₂
  apply app₄ Norm.defGraph
  · apply dt_const
  · apply dt_const
  · apply dt_var
  · apply dt_var

def normMorphism (u e : M) : Morphism (Norm.Graph u e) where
  total a := Norm.total e a u
  unique h g := Norm.unique h g
  negative h := h.neg
  implication h := h.imp

theorem normLeaf {u e a d : M} (run : Norm.Graph u e a d) (leaf : Leaf a) : Leaf d := by
  obtain ⟨i,j,eq | eq | eq⟩ := leaf
  · subst a
    obtain ⟨k,l,rfl,_,_⟩ := run.eq
    exact ⟨k,l,.inl rfl⟩
  · subst a
    obtain ⟨k,l,rfl,_,_⟩ := run.mem
    exact ⟨k,l,.inr (.inl rfl)⟩
  · subst a
    obtain ⟨_,l,rfl,_,_⟩ := run.all
    exact ⟨i,l,.inr (.inr rfl)⟩

#print axioms bounded
#print axioms pull
#print axioms pullFamily
#print axioms substMorphism
#print axioms normMorphism
end LTF.RULES.CodeMap
