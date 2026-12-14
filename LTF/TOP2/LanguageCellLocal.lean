import LTF.TOP2.LanguageCells
import LTF.TOP2.LanguageLocalTerms

/-!
# One two-index test gives bounded first-order separation

Only graphs of standard auxiliary length are used to evaluate an
individual formula. The quantified variables still range over all
members of the given rank, and its free parameters are unrestricted.
Conversely the bounded semantics of the same cell test suffices to
recognize it on graphs in W. This converse concerns its row on W.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
open LTF.G.Numerals (Kit)
variable {α : Type} {r : α → α → Prop} {W : α} {m i j : Nat}

namespace Data
variable (d : Data r W)
include d

section
variable (cells : CellRows r W)
include cells

/-- A fresh slot gives equality by extensionality. Its two membership
tests both use distinct indices, even when i and j are equal. -/
theorem sameOfCells (K : Kit r) (hi : i < m) (hj : j < m) :
    Can K W m (fun v => (v i).val = (v j).val) := by
  have last := Nat.lt_succ_self m
  have left := d.distinctMember cells K last (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi).symm
  have right := d.distinctMember cells K last (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj).symm
  apply (d.allOfMaps (d.equiv left right) (d.mapsOfCells cells K (m+1))).congr
  intro u
  simp only [bindHere,bindEarlier hi,bindEarlier hj]
  constructor
  · intro eq
    apply d.extn
    intro z
    constructor
    · intro hit
      exact (eq ⟨z,d.rank.closed _ (u i).property _ hit⟩).mp hit
    · intro hit
      exact (eq ⟨z,d.rank.closed _ (u j).property _ hit⟩).mpr hit
  · intro e x
    rw [e]

/-- Copying the left value to a fresh index also handles self-membership
without any assumption about cycles. -/
theorem memberOfCells (K : Kit r) (hi : i < m) (hj : j < m) :
    Can K W m (fun v => r (v i).val (v j).val) := by
  have last := Nat.lt_succ_self m
  have left := d.sameOfCells cells K last (Nat.lt_succ_of_lt hi)
  have right := d.distinctMember cells K last (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj).symm
  apply (d.exOfMaps (d.conj left right) (d.mapsOfCells cells K (m+1))).congr
  intro u
  simp only [bindHere,bindEarlier hi,bindEarlier hj]
  exact ⟨fun ⟨x,e,h⟩ => e ▸ h,fun h => ⟨u i,rfl,h⟩⟩

theorem cellBasis (K : Kit r) : Basis K W :=
  ⟨fun {m} _ => d.mapsOfCells cells K m,
    fun {_ _ _} hi hj => d.sameOfCells cells K hi hj,
    fun {_ _ _} hi hj => d.memberOfCells cells K hi hj⟩

theorem localOfCellRows : LocalRows r W :=
  d.rowsOfBasis d.kit (d.cellBasis cells d.kit)

end

theorem cellsLocal (cut : CellSeparation r) : LocalRows r W :=
  d.localOfCellRows (cut.rows W)

private def atValues : Scoped 5 :=
  LTF.B.ArithGraph.conj (entry 0 1 3) (LTF.B.ArithGraph.conj (entry 0 2 4)
    (LTF.B.ArithGraph.disj (LTF.B.ArithGraph.conj (eq 1 2) (LTF.B.ArithGraph.neg (eq 3 4)))
      (LTF.B.ArithGraph.conj (LTF.B.ArithGraph.neg (eq 1 2)) (LTF.B.ArithGraph.mem 3 4))))

private theorem valuesAt (θ : Nat → α)
    (hi : r (θ 1) W) (hj : r (θ 2) W) (hx : r (θ 3) W) (hy : r (θ 4) W) :
    Local r W θ atValues.body ↔
      Entry r (θ 0) (θ 1) (θ 3) ∧ Entry r (θ 0) (θ 2) (θ 4) ∧
        ((θ 1 = θ 2 ∧ θ 3 ≠ θ 4) ∨ (θ 1 ≠ θ 2 ∧ r (θ 3) (θ 4))) := by
  rw [atValues,local_conj,local_conj,
    local_entry (θ := θ) (m := 5) d 0 1 3 hi hx,
    local_entry (θ := θ) (m := 5) d 0 2 4 hj hy,local_disj,
    local_conj,local_conj,local_neg,local_neg]
  <;> rfl

private theorem bounds {s i x : α} (hs : r s W) (e : Entry r s i x) :
    r i W ∧ r x W := by
  obtain ⟨p,hp,h⟩ := e
  exact d.components (d.rank.closed s hs p hp) h

private theorem localCells (θ : Nat → α) (hs : r (θ 0) W)
    (hi : r (θ 1) W) (hj : r (θ 2) W) :
    Local r W θ cellMatrix.body ↔ Cells r (θ 0) (θ 1) (θ 2) := by
  change Local r W θ (existsF (existsF atValues)).body ↔ _
  rw [local_ex]
  have see (x y : Point r W) :=
    d.valuesAt (setAt (setAt θ 3 x.val) 4 y.val) hi hj x.property y.property
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,g⟩ := (local_ex atValues).mp h
    exact ⟨x.val,y.val,(see x y).mp g⟩
  · rintro ⟨a,b,e,f,h⟩
    let x : Point r W := ⟨a,(d.bounds hs e).2⟩
    let y : Point r W := ⟨b,(d.bounds hs f).2⟩
    exact ⟨x,(local_ex atValues).mpr ⟨y,(see x y).mpr ⟨e,f,h⟩⟩⟩

theorem cellRowsOfLocal (rows : LocalRows r W) : CellRows r W := by
  intro i j
  by_cases both : r i W ∧ r j W
  · let θ := fun k : Nat => if k = 1 then i else j
    exact (rows cellMatrix.body θ).congr
      (fun s hs => d.localCells (setAt θ 0 s) hs both.1 both.2)
  · obtain ⟨D,h⟩ := d.diff W W
    refine ⟨D,fun s => (h s).trans ?_⟩
    constructor
    · exact fun z => (z.2 z.1).elim
    · rintro ⟨hs,x,y,e,f,_⟩
      exact (both ⟨(d.bounds hs e).1,(d.bounds hs f).1⟩).elim

theorem local_iff_cells : LocalRows r W ↔ CellRows r W :=
  ⟨d.cellRowsOfLocal,d.localOfCellRows⟩

end Data
#print axioms Data.sameOfCells
#print axioms Data.memberOfCells
#print axioms Data.cellsLocal
#print axioms Data.local_iff_cells
end LTF.TOP2.RangeCut
