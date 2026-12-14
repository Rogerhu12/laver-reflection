import LTF.TOP2.BranchCommon

/-!
# Insert the original numeral name after the five rank names are chosen

The addresses of the existential choices contain every slot in the
syntactic span. Evaluate those addresses once at the zero assignment.
The resulting five arithmetic labels are independent of the eight
parameters. Only after the choices do we substitute a numeral in
slot zero. Each of the eight rank and graph formulas is invariant
under this substitution by its own semantic characterization.
-/
namespace LTF.TOP2.Branch.Fixed
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.ArithGraph (Scoped mem holds_mem)
open LTF.B.EmbeddingFormula (limit aboveOmega rankStage mapsTo)
open LTF.H6.Rank (aboveAt stageAt)
open LTF.H6.FiniteGraph (holds_maps)
open LTF.L1
open LTF.L1.Rows (env)
open LTF.TOP3.Reading (index)
open Compile (eval)
variable {M : Type} [Ops M]

def origin : Nat → Term 8 := Common.terms (fun _ => .num 0)

private theorem stable (xs : List Nat) (p : Fm) (ρ τ : Fin 8 → M) (φ : Nat → Term 8)
    (e : eval φ ρ = eval φ τ) :
    eval (Picks.fill xs p φ) ρ = eval (Picks.fill xs p φ) τ := by
  induction xs generalizing φ with
  | nil => exact e
  | cons i xs ih =>
    rw [Picks.fill]
    apply ih
    rw [Picks.evalPut,Picks.evalPut,e]

theorem constant (ρ τ : Fin 8 → M) : eval origin ρ = eval origin τ :=
  stable [1,2,3,4,5] Common.clauses.body ρ τ (fun _ => .num 0) rfl

private def bindName (φ : Nat → Term 8) (i : Nat) : Form 14 :=
  .eq ((φ i).sub (fun j => .var (param 6 j))) (.var (index 6 i))

private theorem atBindName (φ : Nat → Term 8) (i : Nat) (σ : Fin 14 → M) :
    sat σ (bindName φ i) ↔ eval φ (env 6 σ) i = names σ i := by
  rw [bindName,sat,val_sub] <;> rfl

def five (φ : Nat → Term 8) : Form 14 :=
  .and (bindName φ 1) (.and (bindName φ 2) (.and (bindName φ 3)
    (.and (bindName φ 4) (bindName φ 5))))

theorem atFive (φ : Nat → Term 8) (σ : Fin 14 → M) :
    sat σ (five φ) ↔
      let x := eval φ (env 6 σ)
      x 1 = names σ 1 ∧ x 2 = names σ 2 ∧ x 3 = names σ 3 ∧
        x 4 = names σ 4 ∧ x 5 = names σ 5 := by
  simp only [five,sat_and,atBindName]

theorem insert (φ : Nat → Term 8) (ρ : Fin 8 → M) (K : M) :
    let x := eval φ ρ
    sat (ext (x 5) (ext (x 4) (ext (x 3) (ext (x 2) (ext (x 1) (ext K ρ))))))
      (five φ) := by
  let x := eval φ ρ
  let σ := ext (x 5) (ext (x 4) (ext (x 3) (ext (x 2) (ext (x 1) (ext K ρ)))))
  exact (atFive φ σ).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The last conjunct retains the original graph name. -/
def eight (a : I.Levels) : Form 14 :=
  .and (Top.leftLimit a) (.and (Top.rightLimit a) (.and (Top.beyond a)
    (.and (Top.ordered a) (.and (Top.sourceRank a) (.and (Top.targetRank a)
      (.and (Top.member a 6 2 1) (Top.functionGraph a)))))))

variable {α : Type} {r : α → α → Prop}

private theorem readEight {a : I.Levels} (σ : Fin 14 → M)
    (R : TOP3.Reading a (env 6 σ) r) (θ : Nat → α)
    (links : ∀ i, R.link (names σ i) (θ i)) :
    sat σ (eight a) ↔
      G.Limit r (θ 1) ∧ G.Limit r (θ 2) ∧
      (∃ w, r w (θ 1) ∧ ∀ i, r i w ↔ B.ArithGraph.InOmega r i) ∧
      r (θ 1) (θ 2) ∧ H6.Rank.Stage r (θ 1) (θ 3) ∧
      H6.Rank.Stage r (θ 2) (θ 4) ∧ r (θ 3) (θ 4) ∧
      H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4) := by
  have read (p : Scoped 6) : sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ rfl links
  simp only [eight,sat_and]
  refine and_congr ((read (limit 1)).trans (holds_limit (r := r) (θ := θ) (m := 6) 1)) ?_
  refine and_congr ((read (limit 2)).trans (holds_limit (r := r) (θ := θ) (m := 6) 2)) ?_
  refine and_congr ((read (aboveOmega 1)).trans (aboveAt (r := r) (s := θ) (m := 6) 1)) ?_
  refine and_congr ((read (mem 1 2)).trans (holds_mem (r := r) (s := θ) (m := 6) 1 2)) ?_
  refine and_congr ((read (rankStage 1 3)).trans (stageAt (r := r) (s := θ) (m := 6) 1 3)) ?_
  refine and_congr ((read (rankStage 2 4)).trans (stageAt (r := r) (s := θ) (m := 6) 2 4)) ?_
  refine and_congr ((read (mem 3 4)).trans (holds_mem (r := r) (s := θ) (m := 6) 3 4)) ?_
  exact (read (mapsTo 5 3 4)).trans (holds_maps (r := r) (s := θ) (m := 6) 5 3 4)

variable [IsPA M]

theorem atNames (w : Form 9) (φ : Nat → Term 8) (σ : Fin 14 → M)
    (h : sat σ (five φ))
    (s : Traced (signal w (env 6 σ)) (Ranks (eval φ (env 6 σ)))) :
    sat σ (eight (levels w (φ 4))) := by
  let x := eval φ (env 6 σ)
  have t : Traced (signal w (env 6 σ)) Equalities := s.map (fun _ _ a => a.equality)
  have A := Equalities.atoms t
  let π := Equalities.obj t
  let r := Equalities.mem t
  let R := reading w (φ 4) (env 6 σ) A
  have hist := Ranks.histories s A
  obtain ⟨a,b,c,d,e⟩ := (atFive φ σ).mp h
  apply (readEight σ R (π ∘ names σ) (fun _ => rfl)).mpr
  simp only [Function.comp_apply,← a,← b,← c,← d,← e]
  refine ⟨hist.left,hist.right,?_,?_,hist.source,hist.target,?_,?_⟩
  · exact (aboveAt (r := r) (s := π ∘ x) (m := 6) 1).mp
      (A.positive (s.map (fun _ _ q => q.beyond)))
  · exact A.positive (θ := x) (p := .mem 1 2) (s.map (fun _ _ q => q.order))
  · exact A.positive (θ := x) (p := .mem 3 4) (s.map (fun _ _ q => q.inside))
  · exact (holds_maps (r := r) (s := π ∘ x) (m := 6) 5 3 4).mp
      (A.positive (s.map (fun _ _ q => q.maps)))

#print axioms constant
#print axioms insert
#print axioms atNames
end LTF.TOP2.Branch.Fixed
