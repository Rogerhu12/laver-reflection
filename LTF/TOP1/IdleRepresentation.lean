import LTF.L1.Top

/-! T1-R: an exact original-context diagnostic for a program with
no positive raw edges. The represented formula does not by itself
exclude an idle program, although T09 is false at every six-name
tuple. This lemma keeps the original L1 formulas; it is intended
for the common late-certificate reading as well as H6 tests. -/
namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.I (Levels)
open LTF.L1.Rows (un rel env atUn atRel pop)
variable {M : Type} [Ops M]

theorem representedOfEmpty (a : Levels) (ρ : Fin 8 → M)
    (upper : ∀ x, sat (ext x ρ) a.upper)
    (edge : ∀ x y, ¬ sat (ext x (ext y ρ)) a.edge)
    (copy : ∀ x y, ¬ sat (ext x (ext y ρ)) a.copy) :
    sat ρ a.represented := by
  let raw : Form 9 := .all (.iff (rel 2 a.edge 0 1)
    (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0)))
  let member : Form 11 := .ex (.and (rel 4 a.edge 0 2)
    (.and (un 4 a.upper 0) (rel 4 a.sim 0 1)))
  let image : Form 11 := .ex (.ex (.and (rel 5 a.copy 0 1)
    (.and (un 5 a.lower 0) (rel 5 a.sim 1 2))))
  change sat ρ (.ex (.and (un 1 a.upper 0) (.and raw
    (.all (.all (.imp (un 3 a.upper 1) (.imp (rel 3 a.sim 2 1)
      (.imp (un 3 a.upper 0) (.iff member image)))))))))
  simp only [raw,member,image,sat,sat_ex,sat_and,sat_iff,
    atUn 1,atUn 2,atUn 3,atUn 4,atUn 5,
    atRel 2,atRel 3,atRel 4,atRel 5,pop 0,pop 1,pop 2,pop 3,pop 4]
  refine ⟨num 0,upper _,?_,?_⟩
  · intro x
    exact ⟨fun h => (edge _ _ h).elim,
      fun ⟨⟨z,h⟩,_⟩ => (copy _ _ h).elim⟩
  · intro u v _ _ _
    constructor
    · rintro ⟨x,h,_,_⟩
      exact (edge _ _ h).elim
    · rintro ⟨y,x,h,_,_⟩
      exact (copy _ _ h).elim

theorem orderedFalseOfEmpty (a : Levels) (σ : Fin 14 → M)
    (edge : ∀ x y, ¬ sat (ext x (ext y (env 6 σ))) a.edge) :
    ¬ sat σ (Top.ordered a) := by
  simp only [Top.ordered,Top.member,sat_ex,sat_and,atRel 7,atUn 7,pop 6]
  rintro ⟨x,h,_,_⟩
  exact edge _ _ h

/-- In particular the original represented premise is satisfied
at the idle valuation and no choice of the six names can give T09.
The remaining qualified/retained hypotheses have not been erased. -/
theorem representedIdle (a : Levels) (ρ : Fin 8 → M)
    (upper : ∀ x, sat (ext x ρ) a.upper)
    (edge : ∀ x y, ¬ sat (ext x (ext y ρ)) a.edge)
    (copy : ∀ x y, ¬ sat (ext x (ext y ρ)) a.copy) :
    sat ρ a.represented ∧
      ∀ σ : Fin 14 → M, env 6 σ = ρ → ¬ sat σ (Top.ordered a) :=
  ⟨representedOfEmpty a ρ upper edge copy,fun σ h =>
    orderedFalseOfEmpty a σ (fun x y => by rw [h]; exact edge x y)⟩

#print axioms representedOfEmpty
#print axioms orderedFalseOfEmpty
#print axioms representedIdle
end LTF.TOP1
