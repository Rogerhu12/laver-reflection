import LTF.TOPQUOT.ImageEnv
import LTF.DESCENT.TrialAtoms

/-! The only input table here is the truth predicate from the same
trial. The quotient and its atomic equations are independent of the
choice of any future segment or graph. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

def ofTrial {V : M → Prop} (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V) :
    Table M where
  V := V
  E := Trial.E V
  R := Trial.R V
  defined := d
  eqDef := Trial.eqDef d
  equiv := a.equiv
  congr := a.congr
  eqAt := a.eqAt
  memAt := a.memAt
  neg := t.neg
  imp := t.imp
  all := t.all

namespace Table
variable (D : Table M)

theorem asymm (h : ∀ x y, D.R x y → ¬ D.R y x) :
    ∀ x y, D.edge x y → ¬ D.edge y x := by
  intro x y
  obtain ⟨a,rfl⟩ := D.rep x
  obtain ⟨b,rfl⟩ := D.rep y
  exact h a b

theorem two {x y z : M} (m : ∀ u, D.R u z ↔ D.E u x ∨ D.E u y) :
    G.Double D.edge (D.cls x) (D.cls y) (D.cls z) := by
  intro v
  obtain ⟨u,rfl⟩ := D.rep v
  rw [D.eq_cls,D.eq_cls,D.edge_cls]
  exact m u

theorem imageEq (base : D.E (num 1) (imageName (num 1)))
    (move : ∀ q e f, ImageEnv e f → (D.V (pair q e) ↔ D.V (pair q f))) (x y : M) :
    D.E x y → D.E (imageName x) (imageName y) := by
  let e := pair x (pair y (num 0))
  obtain ⟨f,h⟩ := imageEnv e
  have hx : Lookup e (num 0) x := Assignment.first _ _
  have hy : Lookup e (num 1) y := by
    rw [numeral 0]
    exact (Assignment.tail _ _ _ _).mpr (Assignment.first _ _)
  have out := move (equal (num 0) (num 1)) _ _ h
  rw [D.eqAt _ _ _ _ _ hx hy] at out
  intro eq
  have positive := out.mp eq
  have hit (i a : M) (ha : Lookup e i a) : ∃ z, Lookup f i z ∧ D.E z (imageName a) := by
    rcases h _ _ ha with yes|⟨rfl,yes⟩
    · exact ⟨_,yes,D.equiv.refl _⟩
    exact ⟨_,yes,base⟩
  obtain ⟨u,hu,eu⟩ := hit _ _ hx
  obtain ⟨v,hv,ev⟩ := hit _ _ hy
  exact D.equiv.trans (D.equiv.symm eu) (D.equiv.trans ((D.eqAt _ _ _ _ _ hu hv).mp positive) ev)

theorem shift (base : D.E (num 1) (imageName (num 1)))
    (move : ∀ q e f, ImageEnv e f → (D.V (pair q e) ↔ D.V (pair q f))) :
    D.Shift where
  respects := D.imageEq base move
  base := base
  transfer q e _ := by
    obtain ⟨f,h⟩ := imageEnv e
    exact ⟨f,h,move q e f h⟩

end Table
end LTF.TOPQUOT
