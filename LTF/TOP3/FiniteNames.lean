import LTF.TOP3.OffsetGraph
import LTF.TOP3.StageMatrices

/-!
# The named rows used to construct the quotient

The bisimulation rows, well-foundedness, membership, rank, critical
matrices and a restricted graph scan are listed here. Parameters
remain arbitrary. The table separations are independent of this list.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.Fm (setAt)
open LTF.TOP2.Quotient (matrix holds_matrix represent)
open LTF.TOP2.Quotient.RawCut
open LTF.G (W Slice Level Scan)
variable {M : Type} [Ops M] (A : Family M) {t : M}

def Listed (t : M) (p : B.Fm) :=
  ∀ σ, A.NamedAt t (fun x => LTF.B.Fm.Holds (A.rel t) (setAt σ 0 x) p)

structure Catalog (t : M) : Prop where
  rows : ∀ i, le i t → A.Rows i
  diag : A.Listed t diagonal.body
  flip : A.Listed t flipped.body
  comp : A.Listed t composite.body
  more : A.Listed t extended.body
  good : A.Listed t goodTest
  mem : A.Listed t (matrix (.mem 0 1)).body
  stage : ∀ q : Stage.Query, A.Listed t (matrix q.matrix).body
  graph : ∀ a, A.NamedAt t (Scan (A.rel t) (Level.RecordPart (A.rel t) a (A.Moving t)))

variable {A} {p : B.Fm}

theorem Listed.asName (h : A.Listed t p) (σ : Nat → A.Tag t)
    {P : A.Tag t → Prop} (test : ∀ x, LTF.B.Fm.Holds (A.rel t) (setAt σ 0 x) p ↔ P x) :
    A.NamedAt t P := by
  intro a
  obtain ⟨q,e⟩ := h σ a
  exact ⟨q,fun x k => (e x k).trans (test x)⟩

theorem Listed.asSlice (h : A.Listed t p) (row : A.Rows t) (σ : Nat → A.Tag t)
    {P : A.Tag t → Prop} (test : ∀ x, LTF.B.Fm.Holds (A.rel t) (setAt σ 0 x) p ↔ P x) :
    Slice (A.rel t) P :=
  A.sliceAt row (h.asName σ test)

variable [IsPA M] (C : A.Catalog t)

include C in
theorem Catalog.high : A.Rows t := C.rows t (le_refl t)

include C in
theorem Catalog.bisim : G.Cuts (A.rel t) := by
  constructor
  · intro a
    exact C.diag.asSlice C.high (fun _ => a) (fun x =>
      holds_diagonal (θ := setAt (fun _ => a) 0 x))
  · intro a
    exact C.flip.asSlice C.high (fun _ => a) (fun x =>
      holds_flipped (θ := setAt (fun _ => a) 0 x))
  · intro a
    exact C.comp.asSlice C.high (fun _ => a) (fun x =>
      holds_composite (θ := setAt (fun _ => a) 0 x))
  · intro a x y
    let σ := fun i : Nat => if i = 1 then a else if i = 2 then x else y
    exact C.more.asSlice C.high σ (fun w => holds_extended (θ := setAt σ 0 w))

include C in
theorem Catalog.goodName : A.NamedAt t (W (A.rel t)) := by
  intro a
  have n : A.NamedAt t (W (A.rel t)) :=
    C.good.asName (fun _ => a) (fun x =>
      TOP2.Quotient.Code.holds_good (m := 1) (θ := setAt (fun _ => a) 0 x) 0)
  exact n a

variable (L : Level (A.rel t))

theorem Listed.pull (h : A.Listed t (matrix p).body) (θ : Nat → L.World) :
    A.NamedAt t (L.Pull (fun x => LTF.B.Fm.Holds L.mem (setAt θ 0 x) p)) := by
  obtain ⟨σ,n⟩ := represent L θ
  exact h.asName σ (holds_matrix L p n)

theorem Listed.project (h : A.Listed t (matrix p).body) (row : A.Rows t) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  TOP2.Quotient.validOfSlices L p (fun θ =>
    L.separate (P := fun X => LTF.B.Fm.Holds L.mem (setAt θ 0 X) p)
      (A.sliceAt row (Listed.pull (p := p) L h θ)))

include C in
theorem Catalog.stageCuts : Stage.Cuts L.mem :=
  fun q => Listed.project (p := q.matrix) L (C.stage q) C.high

include C in
theorem Catalog.memberName (X : L.World) :
    A.NamedAt t (L.Pull (fun x => L.mem x X)) :=
  Listed.pull (p := .mem 0 1) L C.mem (fun _ => X)

include C in
theorem Catalog.minimal : Stage.Minimal L.mem :=
  fun X => L.foundation X (A.sliceAt C.high (C.memberName L X))

include C in
theorem Catalog.worldRows : G.Rows L.mem :=
  TOP2.Quotient.rowsOfGood L (A.sliceAt C.high C.goodName)

#print axioms Catalog.bisim
#print axioms Catalog.stageCuts
#print axioms Catalog.minimal
#print axioms Catalog.worldRows
end LTF.TOP3.Offset.Family
