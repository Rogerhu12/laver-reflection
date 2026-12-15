import LTF.TOP2.LanguageAntichain
import LTF.TOP2.LanguagePairs

/-!
# Choosing the omitted labels in one color

A subset of U encodes a value in a block A by omitting one label
from A. For two values we allow the omitted labels to coincide.
All bounds refer to the same independent family U. The witness for
the missing part is the actual difference A ∖ s.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Doubleton)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W U A s : α}

structure Independent (r : α → α → Prop) (W U : α) : Prop where
  inside : r U W
  free : Free r U
  off : ∀ a b, r a U → SubsetOf r b U → (∃ x, r x b) → ¬ r b a

def Missing (r : α → α → Prop) (A s x : α) := r x A ∧ ¬ r x s

def OneGap (r : α → α → Prop) (A s : α) :=
  ∃ a, ∀ x, Missing r A s x ↔ x = a

def TwoGaps (r : α → α → Prop) (A s : α) :=
  ∃ a b, ∀ x, Missing r A s x ↔ x = a ∨ x = b

private theorem narrow {t a b : α} (pair : Doubleton r t a b)
    (small : SubsetOf r s t) (nonempty : ∃ x, r x s) :
    ∃ x y, Doubleton r s x y := by
  obtain ⟨z,hz⟩ := nonempty
  have use (w : α) (hw : r w s) := (pair w).mp (small w hw)
  by_cases ha : r a s
  · by_cases hb : r b s
    · exact ⟨a,b,fun w => ⟨use w,fun e =>
        e.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩⟩
    · exact ⟨a,a,fun w => ⟨fun h => .inl ((use w h).resolve_right (fun e => hb (e ▸ h))),
        fun e => (((e.elim id id).symm) ▸ ha)⟩⟩
  · have all (w : α) (h : r w s) := (use w h).resolve_left (fun e => ha (e ▸ h))
    have hb : r b s := all z hz ▸ hz
    exact ⟨b,b,fun w => ⟨fun h => .inl (all w h),
      fun e => (((e.elim id id).symm) ▸ hb)⟩⟩

namespace Data
variable (d : Data r W) (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x)
    (frame : Independent r W U)
include d prev asymm frame

/-- A nonempty hereditary predicate can be tested on the omitted
labels by ruling out any nonempty bad subfamily disjoint from s. -/
private theorem omissions (sub : SubsetOf r A U) {P : α → Prop} (test : Rep r W P)
    (down : ∀ t b, P t → SubsetOf r b t → (∃ x, r x b) → P b)
    (inh : ∀ t, P t → ∃ x, r x t) :
    Rep r W (fun s => SubsetOf r s U ∧
      ∃ t, (∀ x, r x t ↔ Missing r A s x) ∧ P t) := by
  obtain ⟨a,one⟩ := d.rows.two A A
  have full := d.up prev asymm U frame.inside frame.free frame.off a
  have has := d.meets (d.mem W)
  obtain ⟨D,bad⟩ := d.both (d.sub A) (d.both has (d.compl test))
  have avoids := d.avoid prev asymm U frame.inside frame.free frame.off D
  apply (d.both (d.sub U) (d.both (d.compl full) (d.compl avoids))).congr
  intro s _
  constructor
  · rintro ⟨su,miss,good⟩
    obtain ⟨t,row⟩ := d.diff A s
    have ta : SubsetOf r t A := fun x h => ((row x).mp h).1
    have tu : SubsetOf r t U := fun x h => sub x (ta x h)
    have tw := d.rank.containSubset frame.inside tu
    have occupied : ∃ x, r x t := by
      apply Classical.byContradiction
      intro none
      exact miss ⟨su,A,(one A).mpr (.inl rfl),fun x h =>
        Classical.byContradiction fun no => none ⟨x,(row x).mpr ⟨h,no⟩⟩⟩
    refine ⟨su,t,row,Classical.byContradiction ?_⟩
    intro fail
    obtain ⟨x,hx⟩ := occupied
    exact good ⟨su,t,(bad t).mpr ⟨tw,ta,⟨x,hx,d.rank.closed _ tw x hx⟩,fail⟩,tu,
      fun y hy h => ((row y).mp h).2 hy⟩
  · rintro ⟨su,t,row,h⟩
    refine ⟨su,?_,?_⟩
    · rintro ⟨_,b,ba,bs⟩
      have eq := ((one b).mp ba).elim id id
      subst b
      obtain ⟨x,hx⟩ := inh t h
      have gap := (row x).mp hx
      exact gap.2 (bs x gap.1)
    · rintro ⟨_,b,bd,_,away⟩
      obtain ⟨_,ba,⟨x,hx,_⟩,no⟩ := (bad b).mp bd
      apply no
      exact down t b h (fun z hz => (row z).mpr ⟨ba z hz,fun zs => away z zs hz⟩) ⟨x,hx⟩

theorem oneGap (sub : SubsetOf r A U) :
    Rep r W (fun s => SubsetOf r s U ∧ OneGap r A s) := by
  have down (t b : α) (h : ∃ x, Doubleton r t x x) (small : SubsetOf r b t)
      (ne : ∃ y, r y b) : ∃ x, Doubleton r b x x := by
    obtain ⟨x,one⟩ := h
    obtain ⟨y,hy⟩ := ne
    have hit : r x b := (((one y).mp (small y hy)).elim id id) ▸ hy
    exact ⟨x,fun z => ⟨fun hz => (one z).mp (small z hz),
      fun e => (e.elim id id).symm ▸ hit⟩⟩
  have existsMem (t : α) (h : ∃ x, Doubleton r t x x) : ∃ x, r x t := by
    obtain ⟨x,one⟩ := h
    exact ⟨x,(one x).mpr (.inl rfl)⟩
  apply (d.omissions prev asymm frame sub d.singletons down existsMem).congr
  intro s _
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t,row,x,h⟩
    exact ⟨x,fun z => (row z).symm.trans
      ((h z).trans ⟨fun e => e.elim id id,Or.inl⟩)⟩
  · rintro ⟨x,h⟩
    obtain ⟨t,row⟩ := d.diff A s
    exact ⟨t,row,x,fun z => (row z).trans
      ((h z).trans ⟨Or.inl,fun e => e.elim id id⟩)⟩

theorem twoGaps (sub : SubsetOf r A U) :
    Rep r W (fun s => SubsetOf r s U ∧ TwoGaps r A s) := by
  have down (t b : α) (h : ∃ x y, Doubleton r t x y) (small : SubsetOf r b t)
      (ne : ∃ y, r y b) : ∃ x y, Doubleton r b x y := by
    obtain ⟨x,y,pair⟩ := h
    exact narrow pair small ne
  have existsMem (t : α) (h : ∃ x y, Doubleton r t x y) : ∃ z, r z t := by
    obtain ⟨x,y,pair⟩ := h
    exact ⟨x,(pair x).mpr (.inl rfl)⟩
  apply (d.omissions prev asymm frame sub d.doubletons down existsMem).congr
  intro s _
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t,row,x,y,h⟩
    exact ⟨x,y,fun z => (row z).symm.trans (h z)⟩
  · rintro ⟨x,y,h⟩
    obtain ⟨t,row⟩ := d.diff A s
    exact ⟨t,row,x,y,fun z => (row z).trans (h z)⟩

end Data
#print axioms Data.oneGap
#print axioms Data.twoGaps
end LTF.TOP2.RangeCut
