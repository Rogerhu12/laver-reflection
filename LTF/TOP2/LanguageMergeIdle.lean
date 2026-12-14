import LTF.TOP2.LanguageMergeLive

/-!
# The same atomic probes in the absence of late certificates

Each positive raw edge would give a late certificate. With no such
edges the universal matching test holds for every pair of labels.
Consequently the original arithmetic formulas themselves present
one object with no members. No left limit can occur in this case.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model

theorem idle {M : Type} [Ops M] [IsPA M] (p : Form 10) (ρ : Fin 8 → M)
    (h : ¬ Late (check p ρ)) :
    Atoms (signal (wrapper (readF p)) ρ) (fun _ => _root_.Unit.unit) (fun _ _ => False) where
  onto := by
    intro x
    cases x
    exact ⟨num 0,rfl⟩
  eq := by
    intro x y
    refine ⟨fun _ => rfl,?_⟩
    intro _
    apply (atWrapper (readF p) ρ 0 x y).mpr
    refine .inl ⟨rfl,?_⟩
    intro t _ u _ _ hit
    exact (h (lateOfRawMember p (.num 0) (j := 4)
      (ext u (ext t (ext x (ext y ρ)))) 2 1 hit)).elim
  mem := by
    intro x y
    exact ⟨fun e => h (lateOfEdge p ρ x y e),False.elim⟩

#print axioms idle
end LTF.TOP2.Branch.Merge
