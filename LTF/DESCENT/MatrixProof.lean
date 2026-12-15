import LTF.DESCENT.OpenBlock
import LTF.A.InstanceTotal
import LTF.H6.BlockRead
import LTF.H6.Beginning
import LTF.LA7.Zero
import LTF.I.HornUnpack
import LTF.I.PrefixPA

/-! Remove the zero-binder instruction at the exact current depth.
The remaining comparison deals only with a bounded source matrix
at its numerical witness tuple. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
open LTF.I.Translate.PAInd (Derived matrixRow satDerived)
open LTF.I.Translate.PrefixPA (Accept)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {a c d t p u : M}

/-- The same zero rule used by SUPPLY.Blank.matrixOfZero, independent
of the names used in that module's empty-path construction. -/
theorem zeroRow (h : Binders.Prov (num 0) c d p) :
    Derived I.Translate.program (matrixRow c d p) := by
  let σ : Fin 3 → M := ext c (ext d (ext p Fin.elim0))
  have k := (Binders.provAt σ (.num 0) (.var 0) (.var 1) (.var 2)).mpr h
  have f := LTF.A.Model.sound (LA7.zeroBlock [] (.var 0) (.var 1) (.var 2)) σ
  rw [sat] at f
  exact (satDerived σ I.Translate.program
    (B.Internal.nodeT 4 [.var 0,.var 1,.var 2])).mp (f k)

def MatrixAt (t c : M) := ∀ p v, Derived I.Translate.program (matrixRow c t p) →
  w.Words t v → w.reads p v → Accept t c (num 0)

theorem accept (test : w.MatrixAt t c)
    (ord : sat (ext (pair t c) (ext a Fin.elim0)) I.Translate.ordinary)
    (yes : w.reads a u) : Accept t c (num 0) := by
  obtain ⟨p,v,row,r,n⟩ := w.unroll (Binders.peel t c a ord) yes
  exact test p v (zeroRow row) n r

end LTF.DESCENT.World
