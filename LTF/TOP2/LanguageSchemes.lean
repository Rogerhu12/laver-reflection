import LTF.TOP2.BranchBill
import LTF.B.Compute
import LTF.B.HeadGraph

/-!
# Arithmetic certificates for the two fixed schemes

The matrix is an external formula. Its source and conclusion are the
original numerical codes, evaluated in any PA model. The open matrix
test uses tag 7 for separation and tag 8 for replacement.

In FullPrograms one can use the validity supplied by Logic.closeCover
before its final weakening to Wire.price. That intermediate cost is the
original conclusion number. The last lemma below shows that it fits
inside the retained suffix whenever this root address is observed.
-/
namespace LTF.TOP2.Branch.Bill
open LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.B.Raw.ZACode (scheme sepA replA sep_iff repl_iff)
variable {M : Type} [Ops M] [IsPA M]

private theorem accepted {a : B.Raw.A} {o q : Nat}
    (h : a.run (B.cons o q) = 1) :
    Runs a (pair (num o) (num q) : M) (num 1) := by
  have check := (satGraph (M := M) Fin.elim0 a (.num (B.cons o q)) (.num 1)).mp
    (sound (a.ground h) Fin.elim0)
  change Runs a (num (B.cons o q) : M) (num 1) at check
  rw [numCons] at check
  exact check

theorem sepRun (p : Fm) :
    Runs (scheme 7 sepA)
      (pair (num (ZAx.sep p).code : M) (num (ZAx.sep p).form.code)) (num 1) :=
  accepted ((sep_iff _ _).mpr ⟨p,rfl,rfl⟩)

theorem replRun (p : Fm) :
    Runs (scheme 8 replA)
      (pair (num (ZAx.repl p).code : M) (num (ZAx.repl p).form.code)) (num 1) :=
  accepted ((repl_iff _ _).mpr ⟨p,rfl,rfl⟩)

/-- The first inequality pays for closing the old command. The last
two put the old and the renamed codes on the same command tape. -/
theorem timed {ps : List Fm} {z : ZAx} (hz : z.form ∈ ps) (ρ : Fin 8 → M)
    {k : M} {θ : Nat → M} (h : lt (address z.form θ) k) :
    lt (num z.form.code) k ∧
      lt (num z.form.code) (Demand.depth (schedule ps) ρ k) ∧
      lt (Raw.run z.form θ) (Demand.depth (schedule ps) ρ k) :=
  ⟨oldLow (ZAx.closed z) h,bothCodes hz ρ (ZAx.closed z) h⟩

#print axioms sepRun
#print axioms replRun
#print axioms timed
end LTF.TOP2.Branch.Bill
