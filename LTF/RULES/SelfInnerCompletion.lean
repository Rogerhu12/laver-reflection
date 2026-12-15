import LTF.RULES.SelfInnerLiveSaturate

/-! The prefix extension argument uses separation only at the
current admissible assignment. The following helpers expose that
premise so that source-code induction can establish it. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choice.Choices M}
  {p s e k cut n t : M}

private theorem chooseSelf (live : Live D W p s)
    (separate : mark p k e → ¬ mark s k e) (t : M) :
    ∃ P, Free.Legal p s k e t P ∧
      ∀ i y, k = atom 4 i y → P → mark p k e := by
  by_cases universal : ∃ i y, k = atom 4 i y
  · obtain ⟨i,y,rfl⟩ := universal
    refine ⟨mark p (atom 4 i y) e,?_,fun _ _ _ h => h⟩
    exact Free.leafLegal ⟨i,y,.inr (.inr rfl)⟩ id
      (fun no yes => separate yes no)
  · obtain ⟨P,legal⟩ := Free.chooseBit (fun h => live.leaf h) separate t
    exact ⟨P,legal,fun i y eq _ => (universal ⟨i,y,eq⟩).elim⟩

theorem advanceWith (live : Live D W p s)
    (closed : SelfClosed p s e cut)
    (separate : ∀ c, lt c cut → mark p c e → ¬ mark s c e)
    (below : lt k cut) (compatible : Compatible p s k e t) :
    ∃ u, Compatible p s (S k) e u ∧
      ∀ c, lt c k → (bit t c ↔ bit u c) := by
  obtain ⟨P,legal,guard⟩ := chooseSelf live (separate k below) t
  obtain ⟨u,full,old,top⟩ := Free.advance compatible.1 legal
  have lowerLaw : SelfExtension.Law k u := by
    intro i y small yes
    exact (old _ (lt_trans (Choice.rightSmall 4 i y) small)).mp
      (compatible.2 i y small ((old _ small).mpr yes))
  refine ⟨u,⟨full,?_⟩,old⟩
  intro i y small yes
  rcases lt_succ.mp small with low | eq
  · exact lowerLaw i y low yes
  · subst k
    have marked := guard i y rfl (top.mp yes)
    have bodyTable : Compatible p s (S y) e u :=
      ⟨full.atCode (lt_trans (Choice.rightSmall 4 i y) (lt_succ_self _)),
        lowerLaw.restrict (succ_le_of_lt (Choice.rightSmall 4 i y))⟩
    exact (closed i y below marked u bodyTable).mpr trivial

theorem extendWith (live : Live D W p s)
    (closed : SelfClosed p s e cut)
    (separate : ∀ c, lt c cut → mark p c e → ¬ mark s c e)
    (compatible : Compatible p s n e t) :
    ∃ u, Compatible p s cut e u ∧
      ∀ c, lt c n → (bit t c ↔ bit u c) := by
  let R := fun j => le j cut → ∃ u, Compatible p s j e u ∧
    ∀ c, lt c n → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold Definable R le Compatible Free.Compatible Free.Laws
      SelfExtension.Law negCode atom
    repeat' first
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
    exact ⟨t,compatible.restrict (zero_le _),fun _ _ => Iff.rfl⟩
  · intro j ih room
    have below : lt j cut := lt_of_lt_of_le (lt_succ_self _) room
    by_cases old : lt j n
    · exact ⟨t,compatible.restrict (succ_le_of_lt old),fun _ _ => Iff.rfl⟩
    · obtain ⟨z,prefixTable,keep⟩ := ih (.inl below)
      obtain ⟨u,full,new⟩ := advanceWith live closed separate below prefixTable
      exact ⟨u,full,fun c hc =>
        (keep c hc).trans (new c (lt_of_lt_of_le hc (le_of_not_lt old)))⟩

theorem completeWith (live : Live D W p s)
    (closed : SelfClosed p s e cut)
    (separate : ∀ c, lt c cut → mark p c e → ¬ mark s c e) :
    ∃ t, Compatible p s cut e t := by
  have empty : Compatible p s (num 0) e (num 0) :=
    ⟨⟨fun c h => (not_lt_zero c h).elim,fun c h => (not_lt_zero c h).elim⟩,
      fun _ _ h _ => (not_lt_zero _ h).elim⟩
  obtain ⟨t,full,_⟩ := extendWith live closed separate empty
  exact ⟨t,full⟩

#print axioms advanceWith
#print axioms extendWith
#print axioms completeWith
end LTF.RULES.SelfInner
