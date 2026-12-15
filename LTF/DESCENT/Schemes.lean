import LTF.DESCENT.Fixed

/-! A single closed instance of each scheme suffices to test whether
a proposed unconditional proof can work. The matrices do not use
parameters or any nonstandard free variable convention. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6
open LTF.B (ZAx IsSucc)
open LTF.B.Fm (Holds)
open LTF.B.ZFHelpers (separation replacement uniqueOutput)
variable {M : Type} [Ops M] [IsPA M]

def inhabitedMatrix := B.Fm.neg (B.emptyAt 0)
def nextMatrix := B.succAt 0 1

private theorem sepClosed :
    (ZAx.sep inhabitedMatrix).form = separation inhabitedMatrix := rfl

private theorem replClosed :
    (ZAx.repl nextMatrix).form = replacement nextMatrix := rfl

theorem noSeparation (M : Type) [Ops M] [IsPA M] :
    Refuted M (.sep inhabitedMatrix) := by
  intro g
  obtain ⟨θ,h⟩ := realization (ZAx.sep inhabitedMatrix).form g
  have rule : ∀ a : Base M, ∃ y, ∀ x, rel x y ↔ rel x a ∧ ¬ ∀ u, ¬ rel u x := by
    rw [sepClosed] at h
    simp only [separation,inhabitedMatrix,B.holds_exF,B.holds_iffF,B.holds_andF,
      B.holds_emptyAt,B.Fm.Holds] at h
    exact h
  obtain ⟨y,hy⟩ := rule (naturals M)
  have allS : ∀ k, rel (natName (S k)) y := by
    intro k
    refine (hy _).mpr ⟨inNaturals _,fun emp => emp (natName k) ?_⟩
    exact (Omega.step (num 0) k _).mpr (.inr rfl)
  have hz := (hy _).mp (forcedOrdinal allS).1
  exact hz.2 (Omega.zero _)

private theorem functional (x : Base M) (inX : rel x (naturals M)) :
    ∃ y, IsSucc rel x y ∧ ∃ t, t = y ∧ ∀ u, IsSucc rel x u → u = t := by
  obtain ⟨k,rfl⟩ := ofNaturals inX
  refine ⟨_,Omega.step (num 0) k,_,rfl,fun u hu => ?_⟩
  exact Semantics.extensional fun z => (hu z).trans ((Omega.step (num 0) k z).symm)

theorem noReplacement (M : Type) [Ops M] [IsPA M] :
    Refuted M (.repl nextMatrix) := by
  intro g
  obtain ⟨θ,h⟩ := realization (ZAx.repl nextMatrix).form g
  have rule : ∀ a : Base M,
      (∀ x, rel x a → ∃ y, IsSucc rel x y ∧ ∃ t, t = y ∧ ∀ u, IsSucc rel x u → u = t) →
      ∃ y, ∀ z, rel z y ↔ ∃ x, rel x a ∧ IsSucc rel x z := by
    rw [replClosed] at h
    simp only [replacement,uniqueOutput,nextMatrix,B.holds_exF,B.holds_iffF,
      B.holds_andF,B.holds_succAt,B.Fm.Holds] at h
    exact h
  obtain ⟨y,hy⟩ := rule (naturals M) functional
  have allS : ∀ k, rel (natName (S k)) y :=
    fun k => (hy _).mpr ⟨_,inNaturals k,Omega.step (num 0) k⟩
  obtain ⟨x,_,hzero⟩ := (hy _).mp (forcedOrdinal allS).1
  exact Omega.zero _ x ((hzero x).mpr (.inr rfl))

end LTF.DESCENT
