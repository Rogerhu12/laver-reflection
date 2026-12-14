import LTF.TOP2.TagRel
import LTF.TOP2.TagProjection

/-!
# The numeric row of the certified reading

The zero range test recognizes exactly the numeric labels. It is a
single observation, so it selects all of them on the zeroth level
without any numerical bound on their indices. A coded bisimulation
cannot identify an input with one of its members, by taking a minimum
of the crossing pairs in that very code.
-/
namespace LTF.TOP2.Natural
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.D.Internal.Supply (trial5)
open TagLevel (reader)
open TagReads (Node R test zeroCell atZero)
open TagProjection (Projects)

variable (f : Form 10) {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M)
  (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))

def beta (i : M) : Node f ρ :=
  ⟨pair (num 0) i,TagAdmit.number f (test f) ρ p hp i⟩

include hp in
theorem below (x : Node f ρ) (j : M) :
    R f ρ x (beta f ρ p hp j) ↔ ∃ i, lt i j ∧ x = beta f ρ p hp i := by
  let o := Intersections.combine f reader (Probes.test f reader (test f))
  refine (TagLevel.underNumber f o ρ x.val j).trans ?_
  exact ⟨fun ⟨i,e,h⟩ => ⟨i,h,Subtype.ext e⟩,fun ⟨i,h,e⟩ => ⟨i,congrArg Subtype.val e,h⟩⟩

include hp in
theorem member (i j : M) : R f ρ (beta f ρ p hp i) (beta f ρ p hp j) ↔ lt i j := by
  rw [below f ρ p hp]
  constructor
  · rintro ⟨k,h,e⟩
    have eq : i = k := (pair_inj (congrArg Subtype.val e)).2
    exact eq.symm ▸ h
  · exact fun h => ⟨i,h,rfl⟩

include tr hp in
theorem noCross {x y : Node f ρ} (e : R f ρ x y) : ¬ G.Sim (R f ρ) x y := by
  rintro ⟨q,bis,h⟩
  obtain ⟨B,dB,agree⟩ := TagReads.represented f ρ p hp q
  let U := TagAdmit.Admit f (test f) ρ
  let E := TagAdmit.edge f (test f) ρ
  let D := fun u => ∃ v, U v ∧ E u v ∧ B u v
  have dU := TagAdmit.admitDef f (test f) ρ
  have dE : Definable₂ E := LabelProfiles.binary (TagAdmit.edgeForm f (test f)) ρ
  have dD : Definable D :=
    dp_ex (R := fun a : Fin 1 → M => fun v => U v ∧ E (a 0) v ∧ B (a 0) v)
      (dp_and (app₁ dU (dt_var 0)) (dp_and
        (app₂ dE (dt_var 1) (dt_var 0)) (app₂ dB (dt_var 1) (dt_var 0))))
  have start : D x.val := ⟨y.val,y.property,e,(agree x y).mpr h⟩
  obtain ⟨z,⟨v,hv,edge,read⟩,minimal⟩ :=
    TagAdmit.definableMinimum f (test f) ρ tr p hp dD x start
  let w : Node f ρ := ⟨v,hv⟩
  obtain ⟨u,uz,hit⟩ := (bis z w ((agree z w).mp read)).2 z edge
  exact minimal u uz ⟨z.val,z.property,uz,(agree u z).mpr hit⟩

include tr hp in
theorem similar (i j : M) :
    G.Sim (R f ρ) (beta f ρ p hp i) (beta f ρ p hp j) ↔ i = j := by
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  have eqv := TagRel.equivalence f ρ tr p hp pos
  constructor
  · intro h
    rcases lt_trichotomy i j with l|e|r
    · exact (noCross f ρ tr p hp ((member f ρ p hp i j).mpr l) h).elim
    · exact e
    · exact (noCross f ρ tr p hp ((member f ρ p hp j i).mpr r) (eqv.symm h)).elim
  · rintro rfl
    exact eqv.refl _

include tr hp in
theorem numbers :
    ∃ w : Node f ρ, ∀ x : Node f ρ, R f ρ x w ↔ ∃ i, x = beta f ρ p hp i := by
  let P := test f
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  let U := fun z : M => sat (ext z (ext zeroCell ρ)) (G.UnitPA.Coded.data f reader).range
  have dU : Definable U :=
    app₂ (LabelProfiles.binary (G.UnitPA.Coded.data f reader).range ρ)
      (dt_var 0) (dt_const zeroCell)
  let F := fun x : Node f ρ => TagExact.Digit x.val
  have agree (x : Node f ρ) : U x.val ↔ F x := atZero f ρ x.val
  let d := S (zeroCell : M)
  have stable (x y : Node f ρ) (h : Scan.Like f ρ (Probes.bound d) x y) (a : F x) : F y :=
    (agree y).mp ((Probes.observed f reader P ρ d x.val y.val zeroCell
      (lt_succ_self _) h).2.2.1.mp ((agree x).mpr a))
  obtain ⟨t,layer⟩ := TagAdmit.layer f P ρ p hp pos (num 0)
  obtain ⟨w,row⟩ := Scan.select f ρ tr p hp pos F dU agree (Probes.bound d) stable t
  refine ⟨w,fun x => (row x).trans ?_⟩
  constructor
  · rintro ⟨_,i,e⟩
    exact ⟨i,Subtype.ext e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(layer _).mpr (TagLevel.number _ _ i),i,rfl⟩

variable {α : Type} {s : α → α → Prop} {q : Node f ρ → α} (H : Projects (R f ρ) s q)

include tr hp H in
theorem irreflexive (X : α) : ¬ s X X := by
  obtain ⟨x,rfl⟩ := H.onto X
  intro loop
  obtain ⟨u,e,h⟩ := (H.mem (q x) x).mp loop
  exact noCross f ρ tr p hp e ((H.same u x).mpr h)

include hp H in
theorem projected (X : α) (j : M) :
    s X (q (beta f ρ p hp j)) ↔ ∃ i, lt i j ∧ X = q (beta f ρ p hp i) := by
  rw [H.mem]
  constructor
  · rintro ⟨x,e,rfl⟩
    obtain ⟨i,h,rfl⟩ := (below f ρ p hp x j).mp e
    exact ⟨i,h,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,(member f ρ p hp i j).mpr h,rfl⟩

include hp H in
theorem empty : G.EmptyAt s (q (beta f ρ p hp (num 0))) := by
  intro X e
  obtain ⟨i,h,_⟩ := (projected f ρ p hp H X (num 0)).mp e
  exact not_lt_zero i h

include hp H in
theorem successor (i : M) :
    B.IsSucc s (q (beta f ρ p hp i)) (q (beta f ρ p hp (S i))) := by
  intro X
  rw [projected f ρ p hp H,projected f ρ p hp H]
  constructor
  · rintro ⟨j,h,e⟩
    rcases lt_succ.mp h with h|rfl
    · exact .inl ⟨j,h,e⟩
    · exact .inr e
  · rintro (⟨j,h,e⟩|e)
    · exact ⟨j,lt_succ.mpr (.inl h),e⟩
    · exact ⟨i,lt_succ_self _,e⟩

include tr hp H in
theorem omegaRow :
    ∃ W, ∀ X, s X W ↔ ∃ i, X = q (beta f ρ p hp i) := by
  obtain ⟨w,row⟩ := numbers f ρ tr p hp
  refine ⟨q w,fun X => (H.mem X w).trans ?_⟩
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨i,rfl⟩ := (row x).mp h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(row _).mpr ⟨i,rfl⟩,rfl⟩

#print axioms similar
#print axioms numbers
#print axioms irreflexive
#print axioms projected
#print axioms successor
#print axioms omegaRow
end LTF.TOP2.Natural
