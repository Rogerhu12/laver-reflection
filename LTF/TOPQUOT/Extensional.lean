import LTF.TOPQUOT.Relational
import LTF.TOP2.BranchMergePull

/-! Apply the internal translation to the least matching quotient.
The two fixed formulas are exactly the atomic cases of Merge.pull. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2.Branch.Merge

def mergeLanguage : Language where
  eqTest := ⟨pull (.eq 0 1),pull (.eq 1 0)⟩
  memTest := ⟨pull (.mem 0 1),pull (.mem 1 0)⟩

section
variable (w : World M X) (L : Base w.mem)

def merged : Presentation w mergeLanguage L.World where
  proj := L.cls
  rep := L.rep
  mem := L.mem
  eqRead := by
    constructor
    · intro e
      exact (w.standard (pull (.eq 0 1)) e).trans (L.atPull (.eq 0 1) (w.env e))
    intro e
    exact (w.standard (pull (.eq 1 0)) e).trans (L.atPull (.eq 1 0) (w.env e))
  memRead := by
    constructor
    · intro e
      exact (w.standard (pull (.mem 0 1)) e).trans (L.atPull (.mem 0 1) (w.env e))
    intro e
    exact (w.standard (pull (.mem 1 0)) e).trans (L.atPull (.mem 1 0) (w.env e))

noncomputable def extWorld : World M L.World := (merged w L).world

theorem extValue (e i : M) : (extWorld w L).value e i = L.cls (w.value e i) := rfl

theorem extRule (x y : L.World)
    (h : ∀ z, (extWorld w L).mem z x ↔ (extWorld w L).mem z y) : x = y :=
  L.extensional h

theorem extHolds {q : M} (good : WF q) (e : M) :
    (extWorld w L).holds q e ↔ w.holds (mergeLanguage.code q) e :=
  (merged w L).transfer good e

theorem extTable (D : Table M) (A : Base D.edge) {q : M} (good : WF q) (e : M) :
    (extWorld D.raw A).holds q e ↔ D.V (pair (mergeLanguage.code q) e) :=
  (extHolds D.raw A good e).trans (D.transfer (mergeLanguage.formed good) e)

end

#print axioms extRule
#print axioms extTable
end LTF.TOPQUOT
