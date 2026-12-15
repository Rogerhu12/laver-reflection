import LTF.DESCENT.Objects
import LTF.H6.NaturalRead
import LTF.H6.PieceZF

/-! Read a fixed checked formula in the actual bottom valuation. The
counterexamples below concern unconditional validity. The hypotheses
of Pieces.ZF.Case are kept separate. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6
open LTF.B (ZAx)
open LTF.B.Fm (Holds)
variable {M : Type} [Ops M] [IsPA M]

theorem realization (a : B.Fm) (g : Pieces.Good (num a.code : M)) :
    ∃ θ : Nat → Base M, Holds rel θ a := by
  have d : Assignment.Admissible (Tower.names (num 0)) (num 0 : M) :=
    Assignment.admissibleNil (Assignment.defaultDomain (num 0))
  obtain ⟨θ,l⟩ := Binders.assignmentAt d
  exact ⟨θ,(Free.Sound.soundBoth a l).1 (g _ d)⟩

def Refuted (M : Type) [Ops M] (z : ZAx) := ¬ Pieces.Good (num z.form.code : M)

theorem noUnion (M : Type) [Ops M] [IsPA M] : Refuted M .union := by
  intro g
  obtain ⟨θ,h⟩ := realization ZAx.union.form g
  obtain ⟨p,_,avoid⟩ := missingSingleton (M := M)
  obtain ⟨s,hs⟩ := singleSet p
  obtain ⟨a,ha⟩ := pairSet (naturals M) s
  have rule : ∀ a : Base M, ∃ y, ∀ x, rel x y ↔ ∃ t, rel t a ∧ rel x t := by
    simp only [ZAx.form,B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.Holds] at h
    exact h
  obtain ⟨y,hy⟩ := rule a
  apply avoid y
  · intro k
    exact (hy _).mpr ⟨_,(ha _).mpr (.inl rfl),inNaturals _⟩
  · exact (hy p).mpr ⟨s,(ha _).mpr (.inr rfl),(hs p).mpr rfl⟩

theorem noPower (M : Type) [Ops M] [IsPA M] : Refuted M .power := by
  intro g
  obtain ⟨θ,h⟩ := realization ZAx.power.form g
  obtain ⟨p,hp,avoid⟩ := missingSingleton (M := M)
  have rule : ∀ a : Base M, ∃ y, ∀ x, rel x y ↔ ∀ t, rel t x → rel t a := by
    simp only [ZAx.form,B.holds_exF,B.holds_iffF,B.Fm.Holds] at h
    exact h
  obtain ⟨y,hy⟩ := rule (naturals M)
  apply avoid y
  · intro k
    exact (hy _).mpr fun _ hx => belowNatural hx
  · apply (hy p).mpr
    intro z hz
    rw [(hp z).mp hz]
    exact inNaturals _

end LTF.DESCENT
