import LTF.CHOICE.Scope
import LTF.CHOICE.TapePure
import LTF.EXPORT.LogicalZF
import LTF.DESCENT.Digits

namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.DESCENT LTF.G
open LTF.EXPORT.Logical (zfAxioms)
open LTF.LA2.Checker (WF)
variable {M X : Type} [Ops M] [IsPA M] {s : M}

def Replacement (r : X → X → Prop) :=
  ∀ F, Poset.Binary r F → ∀ a, FunctionalOn r F a → Row r (ImageOf r F a)

structure ZFData (r : X → X → Prop) : Prop where
  pair : ∀ x y, ∃ p, Double r x y p
  sep : CutsFor r
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a
  union : ∀ a, Row r (fun x => ∃ t, r t a ∧ r x t)
  power : ∀ a, Row r (fun t => ∀ x, r x t → r x a)
  infinity : ∃ t, InductiveSet r t
  repl : Replacement r

variable (hs : Consistent s)

theorem standard (z : B.ZAx) : B.Fm.Holds (table hs).raw.mem
    ((table hs).raw.env (num 0)) z.form :=
  ((table hs).raw.standard _ _).mp (valid hs (wfNumeral _) (zfAxioms z) _)

theorem rootSlots : Slots (table hs).raw 1
    (fun x e => (table hs).raw.value e (num 0) = x) := by
  intro f h
  cases SlotVar.simple h with
  | root => exact .inr ⟨0,by decide,fun _ _ g => g⟩
  | param x => exact .inl ⟨x,fun _ => rfl⟩

theorem rootStable : Stable (table hs).raw 1
    (fun x e => (table hs).raw.value e (num 0) = x) := by
  intro x e h i l y
  have ne : (num 0 : M) ≠ num i := fun eq => (by omega : 0 ≠ i) (num_inj.mp eq)
  exact ((table hs).raw.other _ _ ne).trans h

theorem comprehension : CutsFor (table hs).raw.mem := by
  intro P d
  obtain ⟨k,_,t,p,w,h⟩ := express d (rootSlots hs) (rootStable hs) 1 (Nat.le_refl _)
  obtain ⟨e,g⟩ := fill (n := 1) (table hs).raw k t
  have eq : (table hs).raw.test p e = P := by
    funext x
    exact propext (h x _ ((table hs).raw.here _ _ _) (g.update (by decide : 0 < 1) x))
  rw [← eq]
  exact slices hs w e

theorem replacement : Replacement (table hs).raw.mem := by
  intro F d a
  have df : TypedPure (table hs).raw.mem id (fun z : (table hs).Domain × (table hs).Domain =>
      F z.2 z.1) := d (.wk .root) .top
  obtain ⟨k,_,t,p,w,h⟩ := express df (rootSlots hs).bind (rootStable hs).bind 2 (Nat.le_refl _)
  obtain ⟨e,g⟩ := fill (n := 2) (table hs).raw k t
  have eq : (table hs).raw.binary p e = F := by
    funext x y
    have init := (table hs).raw.here e (num 0) x
    exact propext (h (y,x) _ ⟨(table hs).raw.here _ _ _,
      ((table hs).raw.other _ _ Code.zeroOne).trans init⟩
      ((g.update (by decide : 0 < 2) x).update (by decide : 1 < 2) y))
  rw [← eq]
  exact images hs w e a

theorem inductiveRow : ∃ t, InductiveSet (table hs).raw.mem t := by
  have h := standard hs .infinity
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_andF,B.holds_emptyAt,
    B.holds_succAt,B.Fm.setAt] at h
  obtain ⟨t,⟨z,emp,hz⟩,step⟩ := h
  refine ⟨t,⟨z,hz,emp⟩,?_⟩
  intro x hx
  obtain ⟨y,g,l⟩ := step x hx
  exact ⟨y,l,g⟩

theorem data : ZFData (table hs).raw.mem where
  pair := by
    have h := standard hs .pair
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.holds_orF,B.Fm.setAt] at h
    exact h
  sep := comprehension hs
  ext := by
    have h := standard hs .ext
    simp [B.ZAx.form,B.Fm.Holds,B.holds_iffF,B.Fm.setAt] at h
    exact h
  foundation := by
    have h := standard hs .foundation
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_emptyAt,B.holds_andF,B.Fm.setAt] at h
    rintro a ⟨x,hx⟩
    exact h a x hx
  union := by
    intro a
    apply ((table hs).raw.unionAt (num 0) a).mp
    refine ((table hs).raw.literally World.unionBody (num 0)).mp ?_ a
    exact valid hs (wfNumeral B.ZAx.union.form) (zfAxioms .union) _
  power := by
    intro a
    apply ((table hs).raw.powerAt (num 0) a).mp
    refine ((table hs).raw.literally World.powerBody (num 0)).mp ?_ a
    exact valid hs (wfNumeral B.ZAx.power.form) (zfAxioms .power) _
  infinity := inductiveRow hs
  repl := replacement hs

namespace ZFData
variable {r : X → X → Prop} (D : ZFData r)
include D

theorem join (a b : X) : Row r (fun x => r x a ∨ r x b) := by
  obtain ⟨p,h⟩ := D.pair a b
  obtain ⟨u,g⟩ := D.union p
  refine ⟨u,fun x => (g x).trans ?_⟩
  constructor
  · rintro ⟨t,ht,l⟩
    rcases (h t).mp ht with rfl | rfl
    · exact .inl l
    exact .inr l
  rintro (l|l)
  · exact ⟨a,(h _).mpr (.inl rfl),l⟩
  exact ⟨b,(h _).mpr (.inr rfl),l⟩

theorem next (x : X) : ∃ y, G.Next r x y := by
  obtain ⟨p,h⟩ := D.pair x x
  obtain ⟨u,g⟩ := D.join x p
  exact ⟨u,fun z => (g z).trans (or_congr Iff.rfl ((h z).trans ⟨fun e => e.elim id id,Or.inl⟩))⟩

theorem empty : ∃ x, EmptyAt r x := by
  obtain ⟨_,⟨x,_,g⟩,_⟩ := D.infinity
  exact ⟨x,g⟩

theorem box (t : X) : ∃ b, ∀ x y, r x t → r y t → ∃ p, r p b ∧ OP r x y p := by
  obtain ⟨u,h⟩ := D.power t
  obtain ⟨v,g⟩ := D.power u
  refine ⟨v,?_⟩
  intro x y hx hy
  obtain ⟨a,ha⟩ := D.pair x x
  obtain ⟨b,hb⟩ := D.pair x y
  obtain ⟨p,hp⟩ := D.pair a b
  refine ⟨p,(g p).mpr ?_,a,b,ha,hb,hp⟩
  intro z hz
  apply (h z).mpr
  rcases (hp z).mp hz with rfl | rfl
  · exact fun i hi => (Or.elim ((ha i).mp hi) id id).symm ▸ hx
  intro i hi
  rcases (hb i).mp hi with rfl | rfl
  · exact hx
  exact hy

end ZFData

theorem numbers : (table hs).raw.NumberOps :=
  ⟨(data hs).ext,(data hs).empty,(data hs).next⟩

#print axioms data
#print axioms numbers
end LTF.CHOICE.Henkin
