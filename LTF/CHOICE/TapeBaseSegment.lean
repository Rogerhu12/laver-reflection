import LTF.CHOICE.Scope
import LTF.CHOICE.TapeDownBase

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

namespace Raw
open Henkin
variable (w : World M X)

theorem rootSlots : Slots w 1
    (fun x e => w.value e (num 0) = x) := by
  intro f h
  cases SlotVar.simple h with
  | root => exact .inr ⟨0,by decide,fun _ _ g => g⟩
  | param x => exact .inl ⟨x,fun _ => rfl⟩

theorem rootStable : Stable w 1
    (fun x e => w.value e (num 0) = x) := by
  intro x e h i l y
  have ne : (num 0 : M) ≠ num i := fun eq => (by omega : 0 ≠ i) (num_inj.mp eq)
  exact (w.other _ _ ne).trans h

theorem comprehension (s : ∀ p, LA2.Checker.WF p → ∀ e, Slice w.mem (w.test p e)) : CutsFor w.mem := by
  intro P d
  obtain ⟨k,_,t,p,v,h⟩ := express d (rootSlots w) (rootStable w) 1 (Nat.le_refl _)
  obtain ⟨e,g⟩ := fill (n := 1) w k t
  have eq : w.test p e = P := by
    funext x
    exact propext (h x _ (w.here _ _ _) (g.update (by decide : 0 < 1) x))
  rw [← eq]
  exact s p v e

theorem replacement (s : ∀ p, LA2.Checker.WF p → ∀ e a,
    FunctionalOn w.mem (w.binary p e) a → Row w.mem (ImageOf w.mem (w.binary p e) a)) :
    Henkin.Replacement w.mem := by
  intro F d a
  have df : TypedPure w.mem id (fun z : X × X =>
      F z.2 z.1) := d (.wk .root) .top
  obtain ⟨k,_,t,p,v,h⟩ := express df (rootSlots w).bind (rootStable w).bind 2 (Nat.le_refl _)
  obtain ⟨e,g⟩ := fill (n := 2) w k t
  have eq : w.binary p e = F := by
    funext x y
    have init := w.here e (num 0) x
    exact propext (h (y,x) _ ⟨w.here _ _ _,
      (w.other _ _ Code.zeroOne).trans init⟩
      ((g.update (by decide : 0 < 2) x).update (by decide : 1 < 2) y))
  rw [← eq]
  exact s p v e a

end Raw

variable (A : X) (x₀ : Point r A)

theorem dataSegment (lim : Limit r l) (stage : RankStage r l A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l) (large : r D.omega l) :
    Henkin.ZFData (D.world A x₀).mem where
  pair := D.segmentPair (D.bound lim stage)
  sep := Raw.comprehension (D.world A x₀) (fun _ w e =>
    D.segmentSlice A x₀ w e (fun _ h _ k => (D.bound lim stage).containSubset h k))
  ext := D.segmentExt (D.bound lim stage).closed
  foundation := D.segmentFoundation (D.bound lim stage).closed
  union := D.segmentUnion (D.bound lim stage)
  power := D.segmentPower lim stage
  infinity := D.infSegment A x₀ lim stage large
  repl := Raw.replacement (D.world A x₀) (fun _ w e =>
    D.segmentImage A x₀ w e lim stage (D.bound lim stage).closed reg)

theorem baseSegment (lim : Limit r l) (stage : RankStage r l A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l) (large : r D.omega l) :
    Base (D.world A x₀).mem :=
  (D.dataSegment A x₀ lim stage reg large).base

#print axioms baseSegment
end LTF.CHOICE.TapeModel.Data
