import LTF.RULES.DistCode
import LTF.RULES.DistPaired

/-! Uniform source challenges separating an internally bounded family
of leaf decisions in two environments. The collection is internal to
PA; no external finiteness of the formula interval is used. -/
namespace LTF.RULES.DistBounds
open LTF.A.Model LTF.H6
open LTF.H6.Free
open Tower (names selector)
open Choice (chart negCode)
open Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M]
variable {F : M → Prop} {h e f k c : M}

def ApartAt (F : M → Prop) (h e f k c b : M) :=
  lt c k → F c → Leaf c → ∀ p s u v,
    Mask (names h) (chart selector) b p s →
    Mask (names h) (chart selector) b u v →
    mark p c e → ¬ mark v c f

private theorem apartDefined (defined : Definable F) (h e f k : M) :
    Definable₂ (ApartAt F h e f k) := by
  unfold Definable₂ ApartAt Leaf atom
  repeat' first
    | apply app₁ defined
    | apply DistCode.maskDef selector
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem later (defined : Definable F)
    (no : ∀ c, lt c k → F c → Leaf c →
      Positive (names h) (chart selector) c e →
      Negative (names h) (chart selector) c f → False) :
    ∃ B, ∀ b, lt B b → ∀ c, lt c k → F c → Leaf c → ∀ p s u v,
      Mask (names h) (chart selector) b p s →
      Mask (names h) (chart selector) b u v →
      mark p c e → ¬ mark v c f := by
  have each (c : M) : Cutoff.Large (ApartAt F h e f k c) := by
    by_cases needed : lt c k ∧ F c ∧ Leaf c
    · have existsBound : ∃ b, ∀ p s u v,
          Mask (names h) (chart selector) b p s →
          Mask (names h) (chart selector) b u v →
          mark p c e → ¬ mark v c f := by
        apply Classical.byContradiction
        intro never
        have witnessAt (b : M) : ∃ p s u v,
            Mask (names h) (chart selector) b p s ∧
            Mask (names h) (chart selector) b u v ∧ mark p c e ∧ mark v c f := by
          apply Classical.byContradiction
          intro none
          apply never
          refine ⟨b,?_⟩
          intro p s u v l r yes bad
          exact none ⟨p,s,u,v,l,r,yes,bad⟩
        apply no c needed.1 needed.2.1 needed.2.2
        · intro b
          obtain ⟨p,s,u,v,l,_,yes,_⟩ := witnessAt b
          exact ⟨p,s,l,byPositive yes⟩
        · intro b
          obtain ⟨p,s,u,v,_,r,_,bad⟩ := witnessAt b
          exact ⟨u,v,r,byNegative bad⟩
      obtain ⟨B,safe⟩ := existsBound
      refine ⟨B,?_⟩
      intro b high _ _ _ p s u v l r yes bad
      exact safe p s u v (weakenBound l (.inl high)) (weakenBound r (.inl high)) yes bad
    · exact ⟨num 0,fun _ _ hc fresh leaf => (needed ⟨hc,fresh,leaf⟩).elim⟩
  obtain ⟨B,bound⟩ := Cutoff.collect k (ApartAt F h e f k) (apartDefined defined h e f k) each
  exact ⟨B,fun b hb c hc => bound b hb c hc hc⟩

theorem booleanCase (defined : Definable F)
    (shape : ∀ d, F d → Leaf d ∨ (∃ a, d = negCode a) ∨ ∃ a b, d = atom 3 a b)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a b, F (atom 3 a b) → F a ∧ F b)
    (fresh : F c) (nonleaf : ¬ Leaf c)
    (left : ∀ d, lt d c → F d → Leaf d →
      Positive (names h) (chart selector) d e →
      Negative (names h) (chart selector) d f → False)
    (right : ∀ d, lt d c → F d → Leaf d →
      Positive (names h) (chart selector) d f →
      Negative (names h) (chart selector) d e → False)
    (yes : Positive (names h) (chart selector) c e)
    (no : Negative (names h) (chart selector) c f) : False := by
  have smaller (d : M) (hd : lt d (S c)) (leaf : Leaf d) : lt d c := by
    rcases lt_succ.mp hd with low | eq
    · exact low
    · exact (nonleaf (eq ▸ leaf)).elim
  obtain ⟨B,bound⟩ := later (k := S c) defined
    (fun d hd fd leaf => left d (smaller d hd leaf) fd leaf)
  obtain ⟨K,other⟩ := later (k := S c) defined
    (fun d hd fd leaf => right d (smaller d hd leaf) fd leaf)
  let b := S (add B K)
  have bigB : lt B b := lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)
  have bigK : lt K b := lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
  obtain ⟨p,s,l,fp⟩ := yes b
  obtain ⟨u,v,r,fn⟩ := no b
  obtain ⟨t,w,ct,cw,agree⟩ := DistPaired.complete defined (S c) l r shape underNeg underImp
    (fun d hd fd leaf => bound b bigB d hd fd leaf p s u v l r)
    (fun d hd fd leaf => other b bigK d hd fd leaf u v p s r l)
  exact (fn w cw).mp ((agree c (lt_succ_self _) fresh).mp ((fp t ct).mpr trivial))

#print axioms later
#print axioms booleanCase
end LTF.RULES.DistBounds
