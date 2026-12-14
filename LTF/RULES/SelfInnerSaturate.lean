import LTF.RULES.SelfInnerCopy

/-! Saturate a bounded mask at one admissible assignment, using the
corrected forcing in the binder bodies as well as at the root. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Choice (Next chart)
open Tower (selector)
open Diagonal (Lookup atom)
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {b p s e v i j x y bound cut : M}

theorem unchanged (next : Next e i x v) (old : Lookup e i x)
    (other : Lookup e j y) : Next e j y v := by
  have self : Assignment.Change e i x e := ⟨old,fun _ _ _ h => h⟩
  have same := Copy.updates self next.1
  refine ⟨⟨(same j y).mp other,fun k _ z h => (same k z).mp h⟩,?_⟩
  intro u low changed
  apply next.2 u low
  have selfOther : Assignment.Change e j y e := ⟨other,fun _ _ _ h => h⟩
  have agrees := Copy.updates selfOther changed
  exact ⟨(agrees i x).mp old,fun k _ z h => (agrees k z).mp h⟩

theorem saturate
    (admitted : Assignment.Admissible D e)
    (source : Mask D (chart selector) (Copy.budget e bound b) p s) :
    ∃ r t, Mask D (chart selector) b r t ∧ Free.Includes p s r t ∧
      ∀ i y, le (atom 4 i y) bound → mark r (atom 4 i y) e →
        Forces r t y e True := by
  have oldMask : Mask D (chart selector) b p s :=
    weakenBound source (le_add_right _ _)
  obtain ⟨root,hroot⟩ := Diagonal.existsLookup e (num 0)
  obtain ⟨v,next⟩ := Choice.nextExists e (num 0) root
  have self : Assignment.Change e (num 0) root e := ⟨hroot,fun _ _ _ h => h⟩
  have same := Copy.updates self next.1
  have least : le v e := le_of_not_lt (fun low => next.2 e low self)
  have chosen (i x : M) (hx : Lookup e i x) : Next e i x v :=
    unchanged next hroot hx
  have fixed (i x : M) (hx : Lookup e i x) : Next v i x v :=
    Copy.moveNext (fun k z => (same k z).symm) (chosen i x hx)
  rcases least with lower | eq
  · obtain ⟨r,positive⟩ := Copy.copy v e bound p
    obtain ⟨t,negative⟩ := Copy.copy v e bound s
    have moved : Mask D (chart selector) b r t :=
      recode lower same source positive negative
    obtain ⟨u,w,both,left,right,union,_⟩ := merge oldMask moved
    refine ⟨u,w,both,left,?_⟩
    intro i y small hit
    have atRoot : Copy.Row v e bound (atom 4 i y) e v :=
      .inr ⟨rfl,rfl,small⟩
    have original : mark p (atom 4 i y) e ∨ mark p (atom 4 i y) v :=
      ((union _ _).mp hit).imp_right (fun h => (Copy.copyAt positive atRoot).mp h)
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    have body : Forces p s y v True := by
      rcases original with here | there
      · obtain ⟨z,hz,answer⟩ :=
          ((source _ _ (.inl here)).2.2 i y rfl).1 here x
            (.inr (Tower.available i y e i x hx)) (admitted i x hx)
        obtain rfl := Choice.nextUnique hz (chosen i x hx)
        exact answer
      · have hx' : Lookup v i x := (same i x).mp hx
        obtain ⟨z,hz,answer⟩ :=
          ((source _ _ (.inl there)).2.2 i y rfl).1 there x
            (.inr (Tower.available i y v i x hx')) (admitted i x hx)
        obtain rfl := Choice.nextUnique hz (fixed i x hx)
        exact answer
    have child : Copy.Row v e bound y e v :=
      .inr ⟨rfl,rfl,.inl (lt_of_lt_of_le (Choice.rightSmall 4 i y) small)⟩
    exact (copyForces positive negative child body).mono right
  · subst v
    refine ⟨p,s,oldMask,⟨fun _ _ h => h,fun _ _ h => h⟩,?_⟩
    intro i y _ hit
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨z,hz,answer⟩ :=
      ((source _ _ (.inl hit)).2.2 i y rfl).1 hit x
        (.inr (Tower.available i y e i x hx)) (admitted i x hx)
    obtain rfl := Choice.nextUnique hz (chosen i x hx)
    exact answer


#print axioms saturate
end LTF.RULES.SelfInner
