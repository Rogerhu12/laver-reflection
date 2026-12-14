import LTF.RULES.InstFailure
import LTF.H6.SubstLogic

/-! Normalizing free names does not repair the checked self-instantiation
from InstFailure: every free name in this standard formula is zero, and
all other occurrences are protected by their binders. -/
namespace LTF.RULES.InstNorm
open Laver.Arith LTF.A.Model
open LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

def Protected (u : M) (a : B.Fm) :=
  ∀ j : Nat, a.free j = true → j = 0 ∨ bit u (num j)

private theorem firstZero (u e : M) :
    Aliases.First u e (num 0) (num 0) :=
  ⟨.inl rfl,fun k hk _ => not_lt_zero k hk⟩

private theorem firstProtected {u e i : M} (h : bit u i) :
    Aliases.First u e i i := by
  refine ⟨.inl rfl,?_⟩
  intro k hk allowed
  rcases allowed with rfl | ⟨no,_,_⟩
  · exact lt_irrefl _ hk
  · exact no h

private theorem firstIndex {u e : M} {j : Nat}
    (h : j = 0 ∨ bit u (num j)) : Aliases.First u e (num j) (num j) := by
  rcases h with rfl | h
  · exact firstZero _ _
  · exact firstProtected h

private theorem under {u v : M} {i : Nat} {a : B.Fm}
    (h : Protected u (.all i a)) (add : Aliases.Adds u (num i) v) :
    Protected v a := by
  intro j free
  by_cases eq : j = i
  · exact .inr ((add (num j)).mpr (.inr (congrArg (fun k : Nat => (num k : M)) eq)))
  · have old := h j (by simp [B.Fm.free,eq,free])
    exact old.elim Or.inl (fun hit => .inr ((add (num j)).mpr (.inl hit)))

/-- All names which could change are either zero or protected.
This certificate is independent of the values stored in e. -/
theorem fixed (e u : M) (a : B.Fm) (h : Protected u a) :
    Norm.Graph u e (num a.code) (num a.code) := by
  induction a generalizing u with
  | eq i j =>
    have left : Aliases.First u e (num i) (num i) :=
      firstIndex (h i (by simp [B.Fm.free]))
    have right : Aliases.First u e (num j) (num j) :=
      firstIndex (h j (by simp [B.Fm.free]))
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Norm.record (Norm.empty e) (.inr ⟨num i,num j,num i,num j,
      .inl ⟨left,right,.inl ⟨rfl,rfl⟩⟩⟩)
  | mem i j =>
    have left : Aliases.First u e (num i) (num i) :=
      firstIndex (h i (by simp [B.Fm.free]))
    have right : Aliases.First u e (num j) (num j) :=
      firstIndex (h j (by simp [B.Fm.free]))
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Norm.record (Norm.empty e) (.inr ⟨num i,num j,num i,num j,
      .inl ⟨left,right,.inr ⟨rfl,rfl⟩⟩⟩)
  | neg a ih =>
    have sub : Protected u a := fun j hj => h j hj
    obtain ⟨t,root,cert⟩ := ih u sub
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Norm.record cert (.inr ⟨num a.code,num a.code,num a.code,num a.code,
      .inr (.inl ⟨rfl,rfl,root⟩)⟩)
  | imp a b ih jh =>
    have left : Protected u a := fun j hj => h j (by simp [B.Fm.free,hj])
    have right : Protected u b := fun j hj => h j (by simp [B.Fm.free,hj])
    obtain ⟨s,root₁,cert₁⟩ := ih u left
    obtain ⟨t,root₂,cert₂⟩ := jh u right
    obtain ⟨r,cert,keep₁,keep₂⟩ := Norm.merge cert₁ cert₂
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Norm.record cert (.inr ⟨num a.code,num b.code,num a.code,num b.code,
      .inr (.inr (.inl ⟨rfl,rfl,keep₁ _ _ _ root₁,keep₂ _ _ _ root₂⟩))⟩)
  | all i a ih =>
    obtain ⟨v,add⟩ := Aliases.fresh u (num i)
    obtain ⟨t,root,cert⟩ := ih v (under h add)
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Norm.record cert (.inr ⟨num i,num a.code,v,num a.code,
      .inr (.inr (.inr ⟨rfl,rfl,add,root⟩))⟩)

theorem pathFree (n i j : Nat) (zero : j ≠ 0) (current : j ≠ i) :
    (KFailure.pathFm n i).free j = false := by
  induction n generalizing i with
  | zero => simp [KFailure.pathFm,B.Fm.free,zero,current]
  | succ n ih =>
    by_cases next : j = i+1
    · simp [KFailure.pathFm,B.Fm.free,next]
    · simp [KFailure.pathFm,B.Fm.free,zero,current,next,ih (i+1) next]

theorem denialFree (n j : Nat) (zero : j ≠ 0) :
    (KFailure.denial n).free j = false := by
  by_cases one : j = 1
  · simp [KFailure.denial,B.Fm.free,one]
  · simp [KFailure.denial,B.Fm.free,one,pathFree n 1 j zero one]

theorem formulaFree (j : Nat) (zero : j ≠ 0) :
    InstFailure.formula.free j = false := by
  simp [InstFailure.formula,InstFailure.family,B.Fm.free,denialFree 14 j zero]

theorem fixedFormula (e u : M) :
    Norm.Graph u e (num InstFailure.formula.code) (num InstFailure.formula.code) := by
  apply fixed
  intro j hj
  by_cases zero : j = 0
  · exact .inl zero
  · rw [formulaFree j zero] at hj
    cases hj

theorem output {e u d : M}
    (h : Norm.Graph u e (num InstFailure.formula.code) d) :
    d = num InstFailure.formula.code :=
  Norm.unique h (fixedFormula e u)

theorem notSignedPA :
    PA (.neg (Norm.signed Tower.selector (.num 0) (.num InstFailure.formula.code))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat]
  intro h
  have allSigns := (Norm.sat_signed ρ Tower.selector
    (.num 0) (.num InstFailure.formula.code)).mp h
  apply InstFailure.fails (M := A)
  intro e _
  obtain ⟨d,graph,yes⟩ := allSigns e
  rw [output graph] at yes
  exact yes

#print axioms fixed
#print axioms notSignedPA
end LTF.RULES.InstNorm
