import LTF.GROWTH.Small.Preceding

/-! The first four columns supply the two marks and the two bands.
Both six-point witnesses go to the same initial observation. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (image Edge Saved)
variable {C} {A F : M → M} {K D : M}

theorem earlyDay (l : M) {i : Nat} (h : i ≤ 4) : le (num i) (day l) :=
  le_trans (le_of_not_lt (fun p => Nat.not_lt_of_ge h (num_lt.mp p))) (dayHigh _)

theorem Scene.firstPair (e : Scene C A H l D a F) (g : Spine C r K A)
    (u : Saved s H x (image C.table (F (num 1)) A))
    (v : Saved s H y (image C.table (F (num 3)) A)) :
    Jump H s c a
      (marked H x (image C.table (F (num 0)) A) (image C.table (F (num 1)) A))
      (marked H y (image C.table (F (num 2)) A) (image C.table (F (num 3)) A)) := by
  have z : le (S (S (num 0))) (day l) := by
    rw [← numeral 0,← numeral 1]
    exact earlyDay _ (by decide)
  have t : le (S (S (num 1))) (day l) := by
    rw [← numeral 1,← numeral 2]
    exact earlyDay _ (by decide)
  have src := e.edge _ _ (num_lt.mpr (by decide : 0 < 2)) (earlyDay _ (by decide))
  have lo := src.src.bound (zero_le _)
  refine ⟨e.small,?_,(C.table.graph e.small _ _).mpr
    ⟨lo,src.dst.bound (zero_le _),?_⟩,?_⟩
  · intro i h
    change lt i (J C (F (num 0)) (A (num 0))) at h
    have small := lt_trans h lo
    rw [e.start,g.zero] at h
    exact (C.table.graph e.small _ _).mpr ⟨small,small,e.fix i h⟩
  · have q := e.shift _ z (A (num 0))
    rw [← numeral 0,← numeral 1] at q
    exact q
  intro i h
  exact e.hit t u (by rw [← numeral 1,← numeral 2]; exact v) (le_of_lt h)

theorem Scene.input (e : Scene C A H l D a F) (g : Spine C r K A)
    (p : lt (num 1) s) (hp : lt (num 5) H) (h : S j = H)
    (w : Edge C.table (num 0) H A (image C.table D A))
    (z : Saved s H x (image C.table (F (num 4)) A)) :
    ∃ U V, Input H s c x (J C (F (num 4)) (A (num 0))) (A j) (A H) a U V := by
  let G := fun i => image C.table (F (num i)) A
  have t : ∀ {i k : Nat}, i < k → k ≤ 4 → Edge C.table (num 0) H (G i) (G k) :=
    fun {_ _} u v => e.edge _ _ (num_lt.mpr u) (earlyDay l v)
  have f := t (by decide : 0 < 1) (by decide)
  have q := t (by decide : 2 < 3) (by decide)
  have b := t (by decide : 1 < 4) (by decide)
  have m := t (by decide : 3 < 4) (by decide)
  obtain ⟨y,_,u⟩ := recordFn (n := H) p
    (graphComp (F := A) (G := J C (F (num 1))) g.dag (definableAct C (F (num 1))))
    (fun _ l => f.dst.bound l)
  obtain ⟨v,_,d⟩ := recordFn (n := H) p
    (graphComp (F := A) (G := J C (F (num 3))) g.dag (definableAct C (F (num 3))))
    (fun _ l => q.dst.bound l)
  have pre : lt j H := by rw [← h]; exact lt_succ_self _
  have r : lt (A H) (G 0 (num 0)) := by unfold G; rw [e.start]; exact w.sep
  exact ⟨marked H y (G 0) (G 1),marked H v (G 2) (G 3),hp,⟨w.src.inc pre (le_refl _),r,
    (t (by decide : 1 < 2) (by decide)).sep,m.sep⟩,
    markValid hp f b u z,markValid hp q m d z,e.firstPair g u d,
    z _ (zero_le _),m.dst.bound (zero_le _)⟩

#print axioms Scene.input
end LTF.GROWTH.Small
