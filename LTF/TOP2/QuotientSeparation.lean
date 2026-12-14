import LTF.TOP2.QuotientTransfer

/-!
# A literal raw separation instance for each quotient matrix

The free variable of the set-language separation scheme is slot 0.
The raw test uses the same slot and restricts it to the well-founded
names. Its other variables retain their original representatives.
-/
namespace LTF.TOP2.Quotient
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.G (W)
variable {α : Type} {r : α → α → Prop} (L : G.Level r)

def matrix (p : B.Fm) : Scoped (span p + 1) :=
  conj (Code.good ⟨0,Nat.zero_lt_succ _⟩) (Code.formula p (Compile.slot (span p)))

theorem holds_matrix (p : B.Fm) {σ : Nat → α} {θ : Nat → L.World}
    (h : Names L σ θ) (x : α) :
    Holds r (setAt σ 0 x) (matrix p).body ↔
      L.Pull (fun X => Holds L.mem (setAt θ 0 X) p) x := by
  rw [matrix,holds_conj,Code.holds_good]
  constructor
  · rintro ⟨hx,d⟩
    exact ⟨hx,(evaluate L (rebind L h 0 x hx) p).mp d⟩
  · rintro ⟨hx,d⟩
    exact ⟨hx,(evaluate L (rebind L h 0 x hx) p).mpr d⟩

/-- Keep the matrix as a variable when closing the separation axiom.
Only the open evaluation below uses its explicit syntax. -/
theorem pullOfSeparationAt (p q : B.Fm) (shape : q = (matrix p).body)
    (valid : B.Valid r (B.ZAx.sep q).form) (θ : Nat → L.World) :
    G.Slice r (L.Pull (fun X => Holds L.mem (setAt θ 0 X) p)) := by
  obtain ⟨σ,h⟩ := represent L θ
  intro b
  obtain ⟨d,row⟩ := separate (p := q) valid σ b
  refine ⟨d,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  rw [shape]
  exact holds_matrix L p h x

theorem quotientSeparationAt (p q : B.Fm) (shape : q = (matrix p).body)
    (valid : B.Valid r (B.ZAx.sep q).form) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  validOfSlices L p (fun θ =>
    L.separate (P := fun X => Holds L.mem (setAt θ 0 X) p)
      (pullOfSeparationAt L p q shape valid θ))

theorem pullOfSeparation (p : B.Fm) (valid : ∀ q, B.Valid r (B.ZAx.sep q).form)
    (θ : Nat → L.World) :
    G.Slice r (L.Pull (fun X => Holds L.mem (setAt θ 0 X) p)) := by
  obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (matrix p).body from ⟨_,rfl⟩)
  exact pullOfSeparationAt L p q hq (valid q) θ

theorem quotientSeparation (p : B.Fm) (valid : ∀ q, B.Valid r (B.ZAx.sep q).form) :
    B.Valid L.mem (B.ZAx.sep p).form :=
  validOfSlices L p (fun θ =>
    L.separate (P := fun X => Holds L.mem (setAt θ 0 X) p)
      (pullOfSeparation L p valid θ))

theorem foundationOfSeparation
    (valid : B.Valid r (B.ZAx.sep (matrix (.mem 0 1)).body).form)
    (X : L.World) (ne : ∃ Z, L.mem Z X) :
    ∃ Y, L.mem Y X ∧ ∀ Z, L.mem Z Y → ¬ L.mem Z X :=
  L.foundation X (pullOfSeparationAt L (.mem 0 1) _ rfl valid (fun _ => X)) ne

theorem goodSlice (valid : B.Valid r (B.ZAx.sep (Code.good (m := 1) 0).body).form) :
    G.Slice r (W r) := by
  intro b
  obtain ⟨d,row⟩ := separate valid (fun _ => b) b
  refine ⟨d,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  exact Code.holds_good (m := 1) (θ := setAt (fun _ => b) 0 x) 0

theorem rowsOfSeparation
    (valid : B.Valid r (B.ZAx.sep (Code.good (m := 1) 0).body).form) :
    G.Rows L.mem :=
  rowsOfGood L (goodSlice valid)

theorem updateOfSeparation (valid : ∀ p, B.Valid r (B.ZAx.sep p).form)
    {s n V i y : L.World} (src : H6.FiniteGraph.Maps L.mem s n V)
    (hi : L.mem i n) (hy : L.mem y V) :
    ∃ t, Update.IsUpdate L.mem n V s i y t := by
  refine Update.of_rows (fun {_ _} h => L.extensional h)
    (rowsOfSeparation L (valid _)) ?_ src hi hy
  intro x
  exact separate (quotientSeparation L (.neg (.eq 0 1)) valid) (fun _ => x) s

namespace RawCut
variable {m : Nat} {θ : Nat → α}

/-- Slot p holds the ordered pair being separated. Both components
must lie in t before the two-place test is evaluated. -/
def scan (p t : Fin m) (test : Scoped (m+2)) : Scoped m :=
  let x := u (fresh m)
  let y := fresh (m+1)
  existsF (existsF (conj
    (conj (mem x (u₂ t)) (conj (mem y (u₂ t)) test))
    (orderedPair (u₂ p) x y)))

private theorem holds_scan (p t : Fin m) (test : Scoped (m+2)) (P : α → α → Prop)
    (h : ∀ x y, Holds r (setAt (setAt θ m x) (m+1) y) test.body ↔ P x y) :
    Holds r θ (scan p t test).body ↔ G.Scan r (G.Trim r (θ t) P) (θ p) := by
  simp only [scan,holds_ex,holds_conj,holds_mem,holds_pair,h,
    u₂,read_old,read_new,G.Scan,G.Trim]
  <;> rfl

def diagonal : Scoped 2 := scan 0 1 (eq 2 3)
def flipped : Scoped 2 := scan 0 1 (Code.similar 3 2)
def composite : Scoped 2 :=
  scan 0 1 (existsF (conj (Code.similar (u 2) (fresh 4))
    (Code.similar (fresh 4) (u 3))))
def extended : Scoped 4 :=
  scan 0 1 (disj (Code.similar 4 5) (conj (eq 4 2) (eq 5 3)))

theorem holds_diagonal :
    Holds r θ diagonal.body ↔ G.Scan r (G.Trim r (θ 1) Eq) (θ 0) := by
  unfold diagonal
  apply holds_scan (m := 2) 0 1 (eq 2 3) Eq
  intro x y
  exact Iff.rfl

theorem holds_flipped :
    Holds r θ flipped.body ↔ G.Scan r (G.Trim r (θ 1) (fun x y => G.Sim r y x)) (θ 0) := by
  unfold flipped
  apply holds_scan (m := 2) 0 1 (Code.similar 3 2) (fun x y => G.Sim r y x)
  intro x y
  exact Code.holds_similar (m := 4) 3 2

theorem holds_composite :
    Holds r θ composite.body ↔ G.Scan r (G.Trim r (θ 1) (G.Chain r)) (θ 0) := by
  unfold composite
  apply holds_scan _ _ _ (G.Chain r)
  intro x y
  simp only [holds_ex,holds_conj,Code.holds_similar,read_old,read_new,G.Chain]
  <;> rfl

theorem holds_extended :
    Holds r θ extended.body ↔ G.Scan r (G.Trim r (θ 1) (G.Extra r (θ 2) (θ 3))) (θ 0) := by
  unfold extended
  apply holds_scan _ _ _ (G.Extra r (θ 2) (θ 3))
  intro x y
  simp only [holds_disj,holds_conj,Code.holds_similar,holds_eq,G.Extra]
  <;> rfl

/-- The four cuts needed for the quotient equivalence relation. -/
def matrices : List B.Fm := [diagonal.body,flipped.body,composite.body,extended.body]

private theorem cutAt (valid : ∀ q ∈ matrices, B.Valid r (B.ZAx.sep q).form)
    (f : Scoped m) (hf : f.body ∈ matrices) (σ : Nat → α) {P : α → Prop}
    (ev : ∀ x, Holds r (setAt σ 0 x) f.body ↔ P x) : G.Slice r P := by
  intro b
  obtain ⟨d,h⟩ := separate (p := f.body) (valid f.body hf) σ b
  exact ⟨d,fun x => (h x).trans (and_congr Iff.rfl (ev x))⟩

theorem cutsOfTests (valid : ∀ q ∈ matrices, B.Valid r (B.ZAx.sep q).form) :
    G.Cuts r := by
  constructor
  · intro t
    exact cutAt valid diagonal (.head _) (fun _ => t) (fun x =>
      holds_diagonal (θ := setAt (fun _ => t) 0 x))
  · intro t
    exact cutAt valid flipped (.tail _ (.head _)) (fun _ => t) (fun x =>
      holds_flipped (θ := setAt (fun _ => t) 0 x))
  · intro t
    exact cutAt valid composite (.tail _ (.tail _ (.head _))) (fun _ => t) (fun x =>
      holds_composite (θ := setAt (fun _ => t) 0 x))
  · intro t x y
    let σ := fun i : Nat => if i = 1 then t else if i = 2 then x else y
    exact cutAt valid extended (.tail _ (.tail _ (.tail _ (.head _)))) σ
      (fun w => holds_extended (θ := setAt σ 0 w))

theorem cuts (valid : ∀ q, B.Valid r (B.ZAx.sep q).form) : G.Cuts r :=
  cutsOfTests (fun q _ => valid q)

end RawCut

/-- Include a single raw translation of each requested quotient test.
The same translation works with every assignment of its parameters. -/
def rawMatrices (tests : List B.Fm) : List B.Fm :=
  RawCut.matrices ++ tests.map (fun p => (matrix p).body)

theorem rawMatrices_length (tests : List B.Fm) :
    (rawMatrices tests).length = 4 + tests.length := by
  rw [rawMatrices,List.length_append,List.length_map] <;> rfl

theorem levelOfTests {tests : List B.Fm} (rows : G.Rows r)
    (valid : ∀ p ∈ rawMatrices tests, B.Valid r (B.ZAx.sep p).form) : G.Level r :=
  ⟨rows,RawCut.cutsOfTests (fun q h => valid q (List.mem_append_left _ h))⟩

theorem quotientSeparationOfTests {tests : List B.Fm}
    (valid : ∀ p ∈ rawMatrices tests, B.Valid r (B.ZAx.sep p).form) :
    ∀ p ∈ tests, B.Valid L.mem (B.ZAx.sep p).form := by
  intro p hp
  obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (matrix p).body from ⟨_,rfl⟩)
  have h : q ∈ rawMatrices tests := by
    unfold rawMatrices
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p,hp,hq.symm⟩
  exact quotientSeparationAt L p q hq (valid q h)

/-- Pairing on classes already follows from the raw level. It does
not need a further separation instance to collect all good labels. -/
theorem orderedPairs (X Y : L.World) : ∃ Z, Pair L.mem Z X Y := by
  obtain ⟨U,hu⟩ := L.pairing X X
  obtain ⟨V,hv⟩ := L.pairing X Y
  obtain ⟨Z,hz⟩ := L.pairing U V
  exact ⟨Z,U,V,hu,hv,hz⟩

/-- The quotient equivalence relation needs only four fixed tests
besides the raw row constructions. -/
theorem levelOfSeparation (rows : G.Rows r)
    (valid : ∀ p, B.Valid r (B.ZAx.sep p).form) : G.Level r :=
  ⟨rows,RawCut.cuts valid⟩

#print axioms RawCut.cuts
#print axioms levelOfTests
#print axioms quotientSeparationOfTests
#print axioms orderedPairs
#print axioms levelOfSeparation
#print axioms quotientSeparationAt
#print axioms quotientSeparation
#print axioms foundationOfSeparation
#print axioms rowsOfSeparation
#print axioms updateOfSeparation
end LTF.TOP2.Quotient
