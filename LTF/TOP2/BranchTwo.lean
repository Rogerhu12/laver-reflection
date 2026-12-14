import LTF.TOP2.LanguagePathCommand
import LTF.TOP2.BranchLeastStage

/-!
# The first two ambient powers

Only the number of objects without a two-edge path is taken from
the positive root. Pairing supplies an actual singleton. These
two different short objects exhaust that bound, so every ambient
subset of the singleton is accounted for, including all names
which did not occur in the selected pair.
-/
namespace LTF.TOP2.Branch.FirstTwo
open LTF.TOP3.Command.Heredity.Expiry.Short (formula formulaAt)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {e a t : α}

def Short (r : α → α → Prop) (x : α) :=
  ∀ y, r y x → ∀ z, ¬ r z y

theorem boundShort (h : B.Valid r formula) (a : α) :
    ∃ u v, ∀ x, Short r x → x = u ∨ x = v := by
  have test := h (fun _ => a)
  simp only [formula,formulaAt,
    B.holds_exF,B.holds_andF,B.Fm.Holds] at test
  obtain ⟨u,v,hits⟩ := test
  have hit : ∀ x, x ≠ u → x ≠ v → ∃ y z, r y x ∧ r z y := hits
  refine ⟨u,v,?_⟩
  intro x small
  by_cases eq : x = u
  · exact .inl eq
  apply Or.inr
  apply Classical.byContradiction
  intro no
  obtain ⟨y,z,yx,zy⟩ := hit x eq no
  exact small y yx z zy

structure Initial (r : α → α → Prop) (e a t : α) : Prop where
  empty : ∀ x, ¬ r x e
  one : ∀ x, r x a ↔ x = e
  two : G.Double r e a t
  cover : ∀ x, Short r x → r x t

theorem initial (rows : G.Rows r) (empty : ∀ x, ¬ r x e)
    (h : B.Valid r formula) : ∃ a t, Initial r e a t := by
  obtain ⟨u,v,f⟩ := boundShort h e
  obtain ⟨a,ha⟩ := rows.two e e
  obtain ⟨t,ht⟩ := rows.two e a
  have one (x) : r x a ↔ x = e :=
    (ha x).trans ⟨fun p => p.elim id id,Or.inl⟩
  have se : Short r e := fun x h => (empty x h).elim
  have sa : Short r a := by
    intro x h
    rw [(one x).mp h]
    exact empty
  have ne : e ≠ a := by
    intro p
    have mem := (one e).mpr rfl
    rw [← p] at mem
    exact empty e mem
  refine ⟨a,t,empty,one,ht,?_⟩
  intro x short
  apply (ht x).mpr
  have eu := f e se
  have au := f a sa
  have xu := f x short
  rcases eu with i|i <;> rcases au with j|j <;> rcases xu with k|k <;>
    first | exact .inl (k.trans i.symm) | exact .inr (k.trans j.symm)
          | exact (ne (i.trans j.symm)).elim

namespace Initial
variable (f : Initial r e a t)
include f

theorem classify (x : α) : r x t ↔ SubsetOf r x a := by
  constructor
  · intro m
    rcases (f.two x).mp m with eq|eq
    · rw [eq]
      exact fun y h => (f.empty y h).elim
    rw [eq]
    exact fun _ h => h
  intro sub
  apply f.cover x
  intro y hy
  rw [(f.one y).mp (sub y hy)]
  exact f.empty

theorem firstPower (x : α) : r x a ↔ SubsetOf r x e := by
  constructor
  · intro m
    rw [(f.one x).mp m]
    exact fun _ h => h
  intro sub
  have empty (y) (h : r y x) : False := f.empty y (sub y h)
  apply (f.one x).mpr
  rcases (f.two x).mp (f.cover x (fun y h => (empty y h).elim)) with eq|eq
  · exact eq
  exact (empty e (eq.symm ▸ (f.one e).mpr rfl)).elim

theorem ext (x y : α) (hx : r x t) (hy : r y t)
    (same : ∀ z, r z x ↔ r z y) : x = y := by
  have q := (f.one e).mpr rfl
  rcases (f.two x).mp hx with h|h <;> rcases (f.two y).mp hy with k|k
  · exact h.trans k.symm
  · rw [h,k] at same
    exact (f.empty e ((same e).mpr q)).elim
  · rw [h,k] at same
    exact (f.empty e ((same e).mp q)).elim
  exact h.trans k.symm

theorem subset (i j : α) (hi : r i t ∨ i = t) (ji : r j i)
    (x : α) (sub : SubsetOf r x j) : r x i := by
  rcases hi with low|eq
  · rcases (f.two i).mp low with h|h
    · rw [h] at ji
      exact (f.empty j ji).elim
    rw [h] at ji ⊢
    rw [(f.one j).mp ji] at sub
    exact (f.firstPower x).mpr sub
  rw [eq] at ji ⊢
  exact (f.classify x).mpr (fun z hz => (f.classify j).mp ji z (sub z hz))

theorem trans : G.Closed r t := by
  intro j hj x hx
  exact (f.two x).mpr (.inl ((f.one x).mp ((f.classify j).mp hj x hx)))

end Initial
#print axioms initial
#print axioms Initial.firstPower
#print axioms Initial.classify
end LTF.TOP2.Branch.FirstTwo
