import LTF.TOP2.InterfaceQuotient
import LTF.TOP2.TableSix

/-!
# Ten raw tests give the full table input on a quotient

The translated overlap matrix first checks that the candidate is
well founded. Comparing the same table with itself makes the rest
of the matrix true. Its raw separation instance therefore separates
the well-founded names from any raw set. Filtering the raw row
operations this way supplies quotient rows and recovers insertion.
-/
namespace LTF.TOP2.Interface
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop}

/-- Four raw bisimulation cuts and six translated matrices. -/
def rawTenMatrices : List B.Fm := Quotient.rawMatrices sixMatrices

theorem rawTenMatrices_length : rawTenMatrices.length = 10 := by
  rw [rawTenMatrices,Quotient.rawMatrices_length] <;> rfl

def RawTenSeparation (r : α → α → Prop) :=
  ∀ p ∈ rawTenMatrices, B.Valid r (B.ZAx.sep p).form

private theorem goodByTrue (L : G.Level r) {tests : List B.Fm}
    (sep : ∀ q ∈ Quotient.rawMatrices tests, B.Valid r (B.ZAx.sep q).form)
    (p : B.Fm) (hp : p ∈ tests) (θ : Nat → L.World)
    (all : ∀ X, Holds L.mem (setAt θ 0 X) p) : G.Slice r (G.W r) := by
  obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (Quotient.matrix p).body from ⟨_,rfl⟩)
  have mem : q ∈ Quotient.rawMatrices tests := by
    unfold Quotient.rawMatrices
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p,hp,hq.symm⟩
  intro b
  obtain ⟨d,row⟩ := Quotient.pullOfSeparationAt L p q hq (sep q mem) θ b
  refine ⟨d,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨hx,_⟩
    exact hx
  · intro hx
    exact ⟨hx,all (L.cls x hx)⟩

private theorem identical (f : CutSyntax.Five) (r : α → α → Prop) (z X : α) :
    Holds r (setAt (fun _ => z) 0 X) f.overlap.code.body := by
  apply (f.overlap.eval α r (setAt (fun _ => z) 0 X)).mpr
  change Table.Overlap r z z z z z z X
  exact fun _ _ _ _ => Iff.rfl

theorem goodOfTen (L : G.Level r) (sep : RawTenSeparation r)
    (z : L.World) : G.Slice r (G.W r) :=
  goodByTrue L (tests := sixMatrices) sep CutSyntax.compiled.overlap.code.body
    (.tail _ (.tail _ (.head _))) (fun _ => z) (identical CutSyntax.compiled L.mem z)

/-- An assignment in the validity test provides the seed for finding
an empty object. There is no nonemptiness assumption on the quotient. -/
theorem supportOfTen (L : G.Level r) (sep : RawTenSeparation r) :
    TableSeparation L.mem := by
  have six : SixSeparation L.mem :=
    Quotient.quotientSeparationOfTests L (tests := sixMatrices) sep
  intro p hp θ
  obtain ⟨z,empty⟩ := emptyOfLevel L (θ 0)
  have rows := Quotient.rowsOfGood L (goodOfTen L sep (θ 0))
  exact six.withRows rows empty p hp θ

#print axioms rawTenMatrices_length
#print axioms goodOfTen
#print axioms supportOfTen
end LTF.TOP2.Interface
