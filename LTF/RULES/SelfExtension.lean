import LTF.RULES.SelfSaturation

/-! Compatible tables with all self-instantiation constraints also
extend while preserving an earlier table. The mask must have the
positive closure supplied by SelfSaturation.saturate. -/
namespace LTF.RULES.SelfExtension
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choice.Choices M}
  {b p s e k cut n t : M}

def Law (cut t : M) :=
  ∀ i y, lt (atom 4 i y) cut → (bit t (atom 4 i y) → bit t y)

theorem Law.restrict (law : Law n t) (small : le cut n) : Law cut t :=
  fun i y h => law i y (lt_of_lt_of_le h small)

private theorem choose (mask : Free.Mask D W b p s) (k t : M) :
    ∃ P, Free.Legal p s k e t P ∧
      ∀ i y, k = atom 4 i y → P → mark p k e := by
  by_cases universal : ∃ i y, k = atom 4 i y
  · obtain ⟨i,y,rfl⟩ := universal
    refine ⟨mark p (atom 4 i y) e,?_,fun _ _ _ h => h⟩
    exact Free.leafLegal ⟨i,y,.inr (.inr rfl)⟩ id
      (fun no yes => Free.separate mask _ e yes no)
  · obtain ⟨P,legal⟩ := Free.chooseBit (fun h => mask.leaf k e h)
      (fun yes no => Free.separate mask k e yes no) t
    exact ⟨P,legal,fun i y eq _ => (universal ⟨i,y,eq⟩).elim⟩

theorem advance (mask : Free.Mask D W b p s)
    (closed : ∀ i y, le (atom 4 i y) cut → mark p (atom 4 i y) e →
      Free.Forces p s y e True)
    (below : lt k cut)
    (compatible : Free.Compatible p s k e t) (law : Law k t) :
    ∃ u, Free.Compatible p s (S k) e u ∧ Law (S k) u ∧
      ∀ c, lt c k → (bit t c ↔ bit u c) := by
  obtain ⟨P,legal,guard⟩ := choose (e := e) mask k t
  obtain ⟨u,full,old,top⟩ := Free.advance compatible legal
  refine ⟨u,full,?_,old⟩
  intro i y small yes
  rcases lt_succ.mp small with low | eq
  · have atOld := (old _ low).mpr yes
    exact (old _ (lt_trans (Choice.rightSmall 4 i y) low)).mp (law i y low atOld)
  · subst k
    have marked := guard i y rfl (top.mp yes)
    exact (closed i y (.inl below) marked u
      (full.atCode (lt_trans (Choice.rightSmall 4 i y) (lt_succ_self _)))).mpr trivial

theorem extend (mask : Free.Mask D W b p s)
    (closed : ∀ i y, le (atom 4 i y) cut → mark p (atom 4 i y) e →
      Free.Forces p s y e True)
    (compatible : Free.Compatible p s n e t) (law : Law n t) :
    ∃ u, Free.Compatible p s cut e u ∧ Law cut u ∧
      ∀ c, lt c n → (bit t c ↔ bit u c) := by
  let R := fun j => le j cut → ∃ u, Free.Compatible p s j e u ∧ Law j u ∧
    ∀ c, lt c n → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold Definable R le Free.Compatible Free.Laws Law negCode atom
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
    exact ⟨t,compatible.restrict (zero_le _),
      fun _ _ h _ => (not_lt_zero _ h).elim,fun _ _ => Iff.rfl⟩
  · intro j ih room
    have below : lt j cut := lt_of_lt_of_le (lt_succ_self _) room
    by_cases old : lt j n
    · exact ⟨t,compatible.restrict (succ_le_of_lt old),
        law.restrict (succ_le_of_lt old),fun _ _ => Iff.rfl⟩
    · obtain ⟨z,prefixTable,partialLaw,keep⟩ := ih (.inl below)
      obtain ⟨u,full,fullLaw,new⟩ := advance mask closed below prefixTable partialLaw
      exact ⟨u,full,fullLaw,fun c hc =>
        (keep c hc).trans (new c (lt_of_lt_of_le hc (le_of_not_lt old)))⟩

theorem complete (mask : Free.Mask D W b p s)
    (closed : ∀ i y, le (atom 4 i y) cut → mark p (atom 4 i y) e →
      Free.Forces p s y e True) :
    ∃ t, Free.Compatible p s cut e t ∧ Law cut t := by
  have empty : Free.Compatible p s (num 0) e (num 0) :=
    ⟨fun c h => (not_lt_zero c h).elim,fun c h => (not_lt_zero c h).elim⟩
  have emptyLaw : Law (num 0 : M) (num 0) :=
    fun _ _ h _ => (not_lt_zero _ h).elim
  obtain ⟨t,full,law,_⟩ := extend mask closed empty emptyLaw
  exact ⟨t,full,law⟩

#print axioms advance
#print axioms extend
#print axioms complete
end LTF.RULES.SelfExtension
