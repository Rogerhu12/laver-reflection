import LTF.TOP2.QuotientTransfer

/-!
# Power sets and assignments from adjacent raw levels

First obtain all subsets in the upper quotient using a lower slice
with an upper parameter. Then reflect the one fixed power-set test to
the lower quotient. No power, separation or truth-row premise remains
when the level comes from the common arena language.
-/
namespace LTF.TOP2.Quotient
open LTF.B.Fm (Holds setAt)
open LTF.B.ArithGraph
open LTF.H6.Rank (SubsetOf subsetAt)
open LTF.H6.FiniteGraph (Maps)
open LTF.G (Pure)
variable {α τ : Type} {r : α → α → Prop} {m : Nat} {θ : Nat → α}

def powerAt (x : Fin m) : Scoped m :=
  let P := u (fresh m)
  let z := fresh (m+1)
  existsF (univ (equivF (mem z P) (B.EmbeddingFormula.subset z (u₂ x))))

theorem holds_powerAt (x : Fin m) :
    Holds r θ (powerAt x).body ↔ G.Row r (fun z => SubsetOf r z (θ x)) := by
  simp only [powerAt,holds_ex,holds_univ,holds_equiv,holds_mem,subsetAt,
    u₂,read_old,read_new,G.Row]

theorem subsetPull (L : G.Level r) (C : G.Comprehension r) (X : L.World) :
    G.Slice r (L.Pull (fun Z => G.Sub L.mem Z X)) := by
  let q := B.EmbeddingFormula.subset (m := 2) 0 1
  let σ := fun _ : Nat => X
  have eq : (fun Z => G.Sub L.mem Z X) =
      (fun Z => Holds L.mem (setAt σ 0 Z) q.body) := by
    funext Z
    exact propext (subsetAt (r := L.mem) (s := setAt σ 0 Z) (m := 2) 0 1).symm
  rw [eq]
  exact pullSlice L C q.body σ 0

section Adjacent
variable (A : G.Arena α τ) (k : Nat) {L : G.Level (A.rel k)}
    {M : G.Level (A.rel (k+1))} (adj : G.Adj L M (A.up k))

/-- The raw test is evaluated at the upper cut, then read on old
inputs. Its parameter need not have a representative in the old cut. -/
theorem highCut (read : A.Readable k) (Z : M.World) : adj.HighCut Z := by
  obtain ⟨z,hz,rfl⟩ := M.rep Z
  apply adj.highCut z hz
  have test : Pure (A.rel (k+1)) id
      (fun x => G.W (A.rel (k+1)) x ∧ G.RepresentsMem (A.rel (k+1)) x z) :=
    .both (Pure.good _) (pureMem .root (.param z))
  intro d
  obtain ⟨t,ht⟩ := A.slice (read _ test).2 d
  exact ⟨t,fun x => (ht x).trans (and_congr Iff.rfl
    (and_congr (adj.good x).symm Iff.rfl))⟩

include adj in
theorem powers (read : A.Readable k) (X : L.World) :
    G.Row L.mem (fun s => SubsetOf L.mem s X) := by
  have up := adj.powerAbove X (highCut A k adj read)
    (subsetPull M (A.comprehension k read) (adj.inc X))
  have h := inclusion A k adj (powerAt (m := 1) 0).body (fun _ => X)
  rw [holds_powerAt,holds_powerAt] at h
  exact h.mpr up
end Adjacent

section Arena
variable (A : G.Arena α τ) (D : A.Language) (k : Nat)

include D in
theorem rawComprehension : G.Comprehension (A.rel k) :=
  fun P p => A.slice (D.same k P p)

theorem arenaPowers (X : (A.level D k).World) :
    G.Row (A.level D k).mem (fun s => SubsetOf (A.level D k).mem s X) :=
  powers A k (A.adjacent D k) (D.higher k) X

theorem arenaAssignments (n V : (A.level D k).World) :
    G.Row (A.level D k).mem (fun s => Maps (A.level D k).mem s n V) :=
  assignments (A.level D k) (rawComprehension A D k) (arenaPowers A D k) n V

end Arena

#print axioms highCut
#print axioms powers
#print axioms arenaAssignments
end LTF.TOP2.Quotient
