import LTF.GROWTH.Threshold
import LTF.TOP3.TrialProject
import LTF.TOP3.TrialZero
import LTF.E.PATable

/-! Exact calibration of the first-return threshold by row one.
At k = x+1 the least level is one more than the action on x. The
table and action here are those induced by the supplied certificate. -/
namespace LTF.GROWTH
open Laver.Arith (matrix certF BForm)
open LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.TOP3.Trial (Table tableAt tableOne actAbove lowerAct projectMatrix periodMatrix)
open LTF.E.Coded.PAQuery (Act Entry sat_entry)

variable {M : Type} [Ops M] [IsPA M] {k s x y c j t : M}

def Tested (k s c : M) :=
  sat (ext c (ext s (ext k Fin.elim0))) matrix.toForm

omit [IsPA M] in
theorem hit_iff (k s : M) : Hit k s ↔ ∃ c, Tested k s c := sat_ex ..

theorem Tested.fields (h : Tested k s c) :
    Table s c ∧ le k s ∧ ∀ j, lt j (pow (num 2) k) →
      lt (num 0) j → ¬Entry s c (num 1) j (num 0) := by
  simp only [Tested,matrix,certF,BForm.toForm,sat_and] at h
  have positive : lt (num 0) s := h.1
  have large : lt (num 1) (pow (num 2) s) := by
    have z := pow_lt_pow_two positive
    rw [pow_zero] at z
    exact z
  have tab : sat (ext c (ext s (ext k Fin.elim0))) (tableOK (.var 1) (.var 0)) := by
    simp only [tableOK,sat_and]
    exact ⟨positive,large,h.2.1,h.2.2.1⟩
  refine ⟨(tableAt ..).mp tab,le_of_not_lt (fun f => h.2.2.2.1 (pow_lt_pow_two f)),?_⟩
  intro i hi pos zero
  exact h.2.2.2.2 i hi pos ((sat_entry (ext i (ext c (ext s (ext k Fin.elim0))))
    (.var 2) (.var 1) (.num 1) (.var 0) (.num 0)).mpr zero)

theorem Tested.action (h : Tested (S x) s c) :
    ∃ y, Act s c (num 1) x y := by
  obtain ⟨f,leq,avoid⟩ := h.fields
  have xs := lt_of_lt_of_le (lt_succ_self x) leq
  have large := tableOne f
  have tab := f
  simp only [Table,tableOK,sat_and] at tab
  have spec := E.Coded.PAQuery.Checked.sat_cert (ext c (ext s Fin.elim0))
    (.var 1) (.var 0) large tab.2.2.2
  obtain ⟨z,hz,read⟩ := spec.small (num 1) large (pow (num 2) x) (pow_lt_pow_two xs)
  have ne : z ≠ num 0 := by
    intro er
    subst z
    exact avoid _ (pow_lt_pow_two (lt_succ_self x)) (two_pow_pos _) read
  have v := sound (valueExists (n := 2) (.var 1) (.var 0))
    (ext z (ext s Fin.elim0)) hz ne
  simp only [sat_ex,valueF,dividesF,sat_and,sat,two,Laver.Arith.next,val_lift,val,
    ext_zero] at v
  obtain ⟨y,lo,div,nd⟩ := v
  exact ⟨y,xs,z,read,lo,div,nd⟩

theorem hit_succ : Hit (S x) s ↔ ∃ c y, Table s c ∧ Act s c (num 1) x y := by
  rw [hit_iff]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨y,step⟩ := h.action
    exact ⟨c,y,h.fields.1,step⟩
  · rintro ⟨c,y,f,a⟩
    exact ⟨c,periodMatrix f a (le_refl _)⟩

theorem Hit.above (h : Hit k s) : lt k s := by
  rcases zero_or_succ k with rfl | ⟨x,rfl⟩
  · obtain ⟨c,cert⟩ := (hit_iff ..).mp h
    have f := cert.fields.1
    rw [Table,tableOK,sat_and] at f
    exact f.1
  obtain ⟨c,y,f,a⟩ := hit_succ.mp h
  obtain ⟨_,_,hy,_⟩ := a.2
  exact lt_of_le_of_lt (succ_le_of_lt (actAbove f a)) hy

theorem Least.minimal (h : Least k s) (other : Hit k t) : le s t :=
  le_of_not_lt (fun lo => h.2 t lo other)

theorem Least.zero (h : Least (num 0) s) : s = num 1 := by
  obtain ⟨c,cert⟩ := (hit_iff ..).mp h.1
  obtain ⟨d,_,ok⟩ := TOP3.High.smallZero cert.fields.1
  exact le_antisymm (h.minimal ((hit_iff ..).mpr ⟨d,ok⟩))
    (by rw [numeral 0]; exact succ_le_of_lt (Hit.above h.1))

/-- At the least level the projection to the first level containing
the image must already have the full height of the original table. -/
theorem Least.image (h : Least (S x) s) :
    ∃ c y, Table s c ∧ Act s c (num 1) x y ∧ s = S y := by
  obtain ⟨c,y,f,a⟩ := hit_succ.mp h.1
  obtain ⟨_,_,hy,_⟩ := a.2
  have small : Hit (S x) (S y) := (hit_iff ..).mpr (projectMatrix f a (le_refl _))
  exact ⟨c,y,f,a,le_antisymm (h.minimal small) (succ_le_of_lt hy)⟩

theorem Least.strict (a : Least j t) (b : Least k s) (jk : lt j k) : lt t s := by
  rcases zero_or_succ j with rfl | ⟨u,rfl⟩
  · rw [a.zero,numeral 0]
    exact lt_of_le_of_lt (succ_le_of_lt jk) (Hit.above b.1)
  obtain ⟨x,rfl⟩ := pos_is_succ (lt_trans (zero_lt_succ u) jk)
  obtain ⟨c,y,f,step,exactLevel⟩ := b.image
  have ux : lt u x := lt_of_lt_of_le (lt_succ_self u) (lt_succ.mp jk)
  obtain ⟨v,act,vy⟩ := lowerAct f (tableOne f) ux step
  have hit : Hit (S u) (S v) := (hit_iff ..).mpr (projectMatrix f act (le_refl _))
  rw [exactLevel]
  exact lt_of_le_of_lt (a.minimal hit) (succ_lt_succ vy)

open LaverReflection (each arr less both)
def ordered : Laver.Arith.Form 0 :=
  (each fun j => each fun k => each fun u => each fun v =>
    arr (both (qAt j u) (qAt k v)) (both (less j u) (arr (less j k) (less u v)))) 0

/-- PA also proves strict growth whenever the indicated levels exist. -/
theorem orderedPA : Laver.Arith.PA ordered := by
  apply completeness
  intro A _ _ i k u v h
  let e := ext v (ext u (ext k (ext i Fin.elim0)))
  obtain ⟨a,b⟩ := (sat_and ..).mp h
  have firstAt : Least i u :=
    (qAt_iff e (LaverReflection.slot 0) (LaverReflection.slot 2)).mp a
  have secondAt : Least k v :=
    (qAt_iff e (LaverReflection.slot 1) (LaverReflection.slot 3)).mp b
  exact (sat_and ..).mpr ⟨Hit.above firstAt.1,firstAt.strict secondAt⟩

#print axioms orderedPA
#print axioms Least.image
#print axioms Least.strict
end LTF.GROWTH
