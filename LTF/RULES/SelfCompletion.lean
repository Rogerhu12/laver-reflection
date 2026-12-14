import LTF.H6.FreeUpdate

/-! One actual self-instantiation constraint can be added after raising
the challenge. The target mask extends the original one. This is a
single-constraint completion lemma, not closure under arbitrary logical
rules and not a proof of an H6 Origin. -/
namespace LTF.RULES.SelfCompletion
open LTF.A.Model
open LTF.H6
open Choice (chart)
open Tower (selector)
open Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {b p s e i y cut : M}

/-- The budget pays for recoding the least unchanged assignment back
to e. Every original forced formula remains forced in the extension. -/
theorem single
    (admitted : Assignment.Admissible D e)
    (source : Free.Mask D (chart selector) (Copy.budget e y b) p s)
    (room : lt (atom 4 i y) cut) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧ Free.Includes p s r t ∧
      ∃ z, Free.Compatible r t cut e z ∧
        (bit z (atom 4 i y) → bit z y) := by
  have old : Free.Mask D (chart selector) b p s :=
    Free.weakenBound source (le_add_right _ _)
  have small : lt y cut := lt_trans (Choice.rightSmall 4 i y) room
  by_cases hit : mark p (atom 4 i y) e
  · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    have self : Assignment.Change e i x e := ⟨hx,fun _ _ _ h => h⟩
    obtain ⟨v,next,child⟩ :=
      ((source _ _ (.inl hit)).2.2 i y rfl).1 hit x
        (.inr (Tower.available i y e i x hx)) (admitted i x hx)
    have least : le v e := le_of_not_lt (fun h => next.2 e h self)
    rcases least with lower | eq
    · obtain ⟨r,positive⟩ := Copy.copy v e y p
      obtain ⟨t,negative⟩ := Copy.copy v e y s
      have moved : Free.Mask D (chart selector) b r t :=
        Free.recode lower (Copy.updates self next.1) source positive negative
      have start : Copy.Row v e y y e v := .inr ⟨rfl,rfl,le_refl _⟩
      have body : Free.Forces r t y e True :=
        Free.copyForces positive negative start child
      obtain ⟨u,w,both,left,right⟩ := Free.merge old moved
      obtain ⟨z,compatible⟩ := Free.complete both cut e
      refine ⟨u,w,both,left,z,compatible,fun _ => ?_⟩
      exact ((body.mono right) z (compatible.atCode small)).mpr trivial
    · subst v
      obtain ⟨z,compatible⟩ := Free.complete old cut e
      refine ⟨p,s,old,⟨fun _ _ h => h,fun _ _ h => h⟩,z,compatible,fun _ => ?_⟩
      exact (child z (compatible.atCode small)).mpr trivial
  · obtain ⟨z,compatible⟩ := Free.complete old (atom 4 i y) e
    have law : Free.Legal p s (atom 4 i y) e z False :=
      Free.leafLegal ⟨i,y,.inr (.inr rfl)⟩ hit (fun _ => id)
    obtain ⟨w,extended,_,falseAt⟩ := Free.advance compatible law
    obtain ⟨u,full,keep⟩ := Free.extend old extended cut
    refine ⟨p,s,old,⟨fun _ _ h => h,fun _ _ h => h⟩,u,full,?_⟩
    intro yes
    exact (falseAt.mp ((keep _ (lt_succ_self _)).mpr yes)).elim

/-- A given forcing statement survives the new constraint on every
compatible table. The displayed witness separately proves nonemptiness. -/
theorem preserve {c : M} {P : Prop}
    (admitted : Assignment.Admissible D e)
    (source : Free.Mask D (chart selector) (Copy.budget e y b) p s)
    (forced : Free.Forces p s c e P)
    (room : lt (atom 4 i y) cut) (codeRoom : lt c cut) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧
      (∀ z, Free.Compatible r t cut e z → (bit z c ↔ P)) ∧
      ∃ z, Free.Compatible r t cut e z ∧
        (bit z (atom 4 i y) → bit z y) := by
  obtain ⟨r,t,mask,keep,w,good,law⟩ := single admitted source room
  exact ⟨r,t,mask,fun z h => (forced.mono keep) z (h.atCode codeRoom),
    w,good,law⟩

/-- The challenge increase is allowed by the original Positive
quantifier. Only the one displayed self-instantiation is added here. -/
theorem positive {c : M}
    (admitted : Assignment.Admissible D e)
    (forced : Free.Positive D (chart selector) c e)
    (room : lt (atom 4 i y) cut) (codeRoom : lt c cut) (b : M) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧
      (∀ z, Free.Compatible r t cut e z → bit z c) ∧
      ∃ z, Free.Compatible r t cut e z ∧
        (bit z (atom 4 i y) → bit z y) := by
  obtain ⟨p,s,mask,yes⟩ := forced (Copy.budget e y b)
  obtain ⟨r,t,new,all,w,good,law⟩ := preserve admitted mask yes room codeRoom
  exact ⟨r,t,new,fun z h => (all z h).mpr trivial,w,good,law⟩

#print axioms single
#print axioms positive
end LTF.RULES.SelfCompletion
