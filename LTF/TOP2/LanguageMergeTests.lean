import LTF.TOP2.LanguageMergeIdle

/-!
# The seven separation tests in the original context

The fixed program either has arbitrarily late certificates or has
no positive address. In the first case the scheduled cuts on raw
labels descend to classes. In the second the actual two probes give
one class and an empty relation, so every subset of any member row
is already represented by that same class.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B (Fm)
open FullInput (axiomsAt diagonal tests)
variable (ss rs ps more : List Fm) (c : Term 8) {Δ : Context 14}

private theorem emptyCut (p : Fm) :
    B.Valid (fun _ _ : Unit => False) (B.ZAx.sep p).form := by
  apply ofSlices (p := p)
  intro θ D
  exact ⟨(),fun _ => ⟨False.elim,And.left⟩⟩

/-- The six names may come from any context. The trial, the matrix,
the width and the counters are unchanged by the case distinction. -/
theorem allTests (Δ : Context 14) :
    Interface.InputOfTests (levels (output ss rs ps more) c) Δ := by
  intro N _ _ σ _
  let ρ := env 6 σ
  let p := Bill.program (axiomsAt (diagonal.body :: charges ss) rs)
    (tests (query ps)) (FullInput.Nested.roots more)
  by_cases late : Late (check p ρ)
  · obtain ⟨t,L,_,_,pay,_⟩ := onBranch ss rs ps more ρ late
    exact ⟨L.World,L.mem,⟨L.reading (Equalities.atoms t) c⟩,tables pay⟩
  exact ⟨Unit,fun _ _ => False,
    ⟨reading (wrapper (readF p)) c ρ (idle p ρ late)⟩,fun q _ => emptyCut q⟩

theorem allSeven (Δ : Context 14) :
    Interface.Typed.Seven (levels (output ss rs ps more) c) Δ :=
  Interface.Typed.sevenOfInput (FullInput.labels _ _) (allTests ss rs ps more c Δ)

theorem underPremises (fields : Interface.Premises (levels (output ss rs ps more) c) Δ) :
    Interface.Components (levels (output ss rs ps more) c) Δ :=
  Interface.componentsOfTests (allTests ss rs ps more c Δ) fields

theorem onOriginal (r : I.Lines.Reading) (q : I.Query 8) (P : Form 14)
    (fields : Interface.Premises (levels (output ss rs ps more) c)
      (Interface.Typed.context6 (levels (output ss rs ps more) c) (r.qualified q) P)) :
    Interface.Components (levels (output ss rs ps more) c)
      (Interface.Typed.context6 (levels (output ss rs ps more) c) (r.qualified q) P) :=
  underPremises ss rs ps more c fields

#print axioms allTests
#print axioms allSeven
#print axioms underPremises
#print axioms onOriginal
end LTF.TOP2.Branch.Merge
