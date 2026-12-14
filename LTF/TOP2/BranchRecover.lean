import LTF.TOP2.BranchHistory

/-!
# Positive root for one history and the original graph

Only one history graph is quantified. Its lower entry is both
the source V of mapsTo and the witness used by the restriction.
The old eight fields need their signed clauses on the selected
branch, but no independent positive literals. They are read back
at the very same six names.
-/
namespace LTF.TOP2.Branch.Common
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.ArithGraph (Scoped conj mem holds_conj holds_mem)
open LTF.B.EmbeddingFormula (limit aboveOmega rankStage mapsTo)
open LTF.H6.Rank (stageAt)
open Picks (Has)
variable {α M : Type} {r : α → α → Prop} [Ops M]

def clauses : Scoped 6 :=
  conj (limit 1) (conj (limit 2) (conj (aboveOmega 1)
    (conj (mem 1 2) (conj (common 1 2 3 4) (mapsTo 5 3 4)))))

def goal : Fm := Picks.closeNames [1,2,3,4,5] clauses.body

def terms (φ : Nat → Term 8) :=
  Picks.fill [1,2,3,4,5] clauses.body φ

theorem first (φ : Nat → Term 8) : terms φ 0 = φ 0 :=
  Picks.untouched [1,2,3,4,5] clauses.body φ 0 (by decide)

/-- The common graph yields the original eight formulas under the
same valuation, including the mapsTo argument in slot five. -/
theorem eightAt (rows : G.Rows r) (cuts : RangeCut.Five r) (θ : Nat → α)
    (h : LTF.B.Fm.Holds r θ clauses.body) : LTF.B.Fm.Holds r θ Witnesses.conditions.body := by
  simp only [clauses,holds_conj] at h
  obtain ⟨left,right,above,order,both,graph⟩ := h
  have lim := (holds_limit (r := r) (θ := θ) (m := 6) 2).mp right
  have lt := (holds_mem (r := r) (s := θ) (m := 6) 1 2).mp order
  have joint := (holds_common (r := r) (θ := θ) (m := 6) 1 2 3 4).mp both
  obtain ⟨src,tgt,inside⟩ := stages rows cuts lim.1 lt joint
  change LTF.B.Fm.Holds r θ (conj (limit (m := 6) 1) (conj (limit 2) (conj (aboveOmega 1)
    (conj (mem 1 2) (conj (rankStage 1 3) (conj (rankStage 2 4)
      (conj (mem 3 4) (mapsTo 5 3 4)))))))).body
  simp only [holds_conj]
  exact ⟨left,right,above,order,(stageAt (r := r) (s := θ) (m := 6) 1 3).mpr src,
    (stageAt (r := r) (s := θ) (m := 6) 2 4).mpr tgt,
    (holds_mem (r := r) (s := θ) (m := 6) 3 4).mpr inside,graph⟩

variable [IsPA M] {v : M → Prop} {θ : Nat → M}

theorem readAt (t : Traced v Equalities)
    (rows : G.Rows (Equalities.mem t)) (cuts : RangeCut.Five (Equalities.mem t))
    (old : Traced v (fun k u => Equalities k u ∧ Signed k u Witnesses.conditions.body))
    (positive : Traced v (Has Equalities θ clauses.body)) : Traced v (Ranks θ) := by
  have A := Equalities.atoms t
  have body := A.positive (θ := θ) (p := clauses.body) (positive.map (fun _ _ a => a.2))
  have former := eightAt rows cuts (Equalities.obj t ∘ θ) body
  have signed : Traced v (fun k u => Signed k u Witnesses.conditions.body) :=
    old.map (fun _ _ a => a.2)
  have yes := (A.holds Witnesses.conditions.body signed θ).mpr former
  have add := Picks.appendHit (p := Witnesses.conditions.body) (θ := θ) old
    (fun _ _ a => a.2) yes
  exact Witnesses.ranks (add.map (fun _ _ a => ⟨a.1.1,a.2⟩))

#print axioms first
#print axioms eightAt
#print axioms readAt
end LTF.TOP2.Branch.Common
