import LTF.TOP2.BranchQuotient

/-!
# A reading of the branch on the given PA parameters

The term c names the intended boundary W. Membership in that object
is the lower-domain test and copy is the inclusion on its actual names.
All PA names are upper names, with equality given by the observed
equivalence. There is no assertion that c already has a stage history.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.L1.Rows (un rel env atUn atRel pop)
open LTF.TOP3 (Reading)
open LTF.G.UnitPA (pack)
variable {M : Type} [Ops M] (v : Form 9) (c : Term 8) (ρ : Fin 8 → M)

private def cell {n : Nat} (tag : Nat) (x y : Term n) :=
  pack (.num tag) (pack x y)

private def binary (tag : Nat) : Form 10 :=
  v.sub (Fin.cases (cell tag (.var 0) (.var 1)) (fun i => .var (param 2 i)))

private def lower : Form 9 := v.sub
  (Fin.cases (cell 1 (.var 0) c.lift) (fun i => .var i.succ))

def levels : I.Levels where
  lower := lower v c
  upper := .eq (.var 0) (.var 0)
  copy := .and (F.Internal.skip (lower v c)) (.eq (.var 0) (.var 1))
  sim := binary v 0
  edge := binary v 1

def signal (i : M) := sat (ext i ρ) v

private theorem atBinary (tag : Nat) (x y : M) :
    sat (ext x (ext y ρ)) (binary v tag) ↔ signal v ρ (atom tag x y) := by
  rw [binary,sat_sub,signal]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ v)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem atLower (x : M) :
    sat (ext x ρ) (levels v c).lower ↔ signal v ρ (atom 1 x (val ρ c)) := by
  change sat (ext x ρ) (lower v c) ↔ _
  rw [lower,sat_sub,signal]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ v)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change val (ext x ρ) (cell 1 (.var 0) c.lift) = atom 1 x (val ρ c)
    simp only [cell,pack,val,val_lift]
    <;> rfl
  · rfl

theorem atCopy (x y : M) :
    sat (ext x (ext y ρ)) (levels v c).copy ↔
      signal v ρ (atom 1 x (val ρ c)) ∧ x = y := by
  change sat _ (.and (F.Internal.skip (lower v c)) (.eq (.var 0) (.var 1))) ↔ _
  rw [sat_and,I.sat_skip]
  exact and_congr (atLower v c ρ x) Iff.rfl

theorem atEdge (x y : M) :
    sat (ext x (ext y ρ)) (levels v c).edge ↔ signal v ρ (atom 1 x y) :=
  atBinary v ρ 1 x y

theorem atSame (x y : M) :
    sat (ext x (ext y ρ)) (levels v c).sim ↔ signal v ρ (atom 0 x y) :=
  atBinary v ρ 0 x y

theorem atUpper (x : M) : sat (ext x ρ) (levels v c).upper := rfl

theorem image (x : M) :
    (∃ d, sat (ext d (ext x ρ)) (levels v c).copy) ↔
      signal v ρ (atom 1 x (val ρ c)) := by
  simp only [atCopy]
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem raw : sat (ext (val ρ c) ρ) (levels v c).raw := by
  let a := levels v c
  change sat (ext (val ρ c) ρ) (.all (.iff (rel 2 a.edge 0 1)
    (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0))))
  simp only [sat,sat_iff,sat_and,sat_ex,atRel 2,atRel 3,atUn 2,pop 2,pop 1,pop 0]
  intro x
  exact (atEdge v c ρ x _).trans
    ⟨fun h => ⟨(image v c ρ x).mpr h,atUpper v c ρ x⟩,
      fun h => (image v c ρ x).mp h.1⟩

section
variable {α : Type} {π : M → α} {r : α → α → Prop}

def reading (A : Atoms (signal v ρ) π r) : Reading (levels v c) ρ r where
  link d X := π d = X
  typed d := ⟨fun _ => ⟨_,rfl⟩,fun _ => atUpper v c ρ d⟩
  onto := A.onto
  same := by
    rintro d b _ _ rfl rfl
    exact (atSame v c ρ d b).trans (A.eq _ _)
  mem := by
    rintro d b _ _ rfl rfl
    have edge (x : M) := (atEdge v c ρ x b).trans (A.mem x b)
    constructor
    · rintro ⟨x,h,e⟩
      exact e ▸ (edge x).mp h
    · exact fun h => ⟨d,(edge d).mpr h,rfl⟩

end

#print axioms raw
#print axioms reading
end LTF.TOP2.Branch
