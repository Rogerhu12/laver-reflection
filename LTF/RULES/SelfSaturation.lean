import LTF.H6.FreeUpdate
import LTF.RULES.MaskJoin
import LTF.RULES.CanonicalCompletion

/-! A challenge increase supports all self-instantiation constraints
below one internal cutoff at one assignment. All unchanged updates have
the same least spelling, so a single copy of that spelling suffices.
This does not assert closure under distribution or general substitution. -/
namespace LTF.RULES.SelfSaturation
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
    (source : Free.Mask D (chart selector) (Copy.budget e bound b) p s) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧ Free.Includes p s r t ∧
      ∀ i y, le (atom 4 i y) bound → mark r (atom 4 i y) e →
        Free.Forces r t y e True := by
  have oldMask : Free.Mask D (chart selector) b p s :=
    Free.weakenBound source (le_add_right _ _)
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
    have moved : Free.Mask D (chart selector) b r t :=
      Free.recode lower same source positive negative
    obtain ⟨u,w,both,left,right,union,_⟩ := MaskJoin.merge oldMask moved
    refine ⟨u,w,both,left,?_⟩
    intro i y small hit
    have atRoot : Copy.Row v e bound (atom 4 i y) e v :=
      .inr ⟨rfl,rfl,small⟩
    have original : mark p (atom 4 i y) e ∨ mark p (atom 4 i y) v :=
      ((union _ _).mp hit).imp_right (fun h => (Copy.copyAt positive atRoot).mp h)
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    have body : Free.Forces p s y v True := by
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
    exact (Free.copyForces positive negative child body).mono right
  · subst v
    refine ⟨p,s,oldMask,⟨fun _ _ h => h,fun _ _ h => h⟩,?_⟩
    intro i y _ hit
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨z,hz,answer⟩ :=
      ((source _ _ (.inl hit)).2.2 i y rfl).1 hit x
        (.inr (Tower.available i y e i x hx)) (admitted i x hx)
    obtain rfl := Choice.nextUnique hz (chosen i x hx)
    exact answer

theorem allSelf
    (admitted : Assignment.Admissible D e)
    (source : Free.Mask D (chart selector) (Copy.budget e cut b) p s) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧ Free.Includes p s r t ∧
      ∃ z, Free.Compatible r t cut e z ∧
        ∀ i y, lt (atom 4 i y) cut → (bit z (atom 4 i y) → bit z y) := by
  obtain ⟨r,t,mask,keep,closed⟩ := saturate admitted source
  obtain ⟨z,compatible,canonical⟩ :=
    CanonicalCompletion.existsTable (cut := cut) (e := e) mask
  refine ⟨r,t,mask,keep,z,compatible,?_⟩
  intro i y small yes
  have hit := (canonical _ small ⟨i,y,.inr (.inr rfl)⟩).mp yes
  exact (closed i y (le_of_lt small) hit z
    (compatible.atCode (lt_trans (Choice.rightSmall 4 i y) small))).mpr trivial

/-- Original positive information survives, and the common set of
completions satisfying every displayed instance is nonempty. -/
theorem positive {c : M}
    (admitted : Assignment.Admissible D e)
    (forced : Free.Positive D (chart selector) c e)
    (room : lt c cut) (b : M) :
    ∃ r t, Free.Mask D (chart selector) b r t ∧
      (∀ z, Free.Compatible r t cut e z → bit z c) ∧
      ∃ z, Free.Compatible r t cut e z ∧
        ∀ i y, lt (atom 4 i y) cut → (bit z (atom 4 i y) → bit z y) := by
  obtain ⟨p,s,mask,yes⟩ := forced (Copy.budget e cut b)
  obtain ⟨r,t,new,keep,z,compatible,all⟩ := allSelf admitted mask
  exact ⟨r,t,new,fun u h => ((yes.mono keep) u (h.atCode room)).mpr trivial,
    z,compatible,all⟩

#print axioms unchanged
#print axioms saturate
#print axioms allSelf
#print axioms positive
end LTF.RULES.SelfSaturation
