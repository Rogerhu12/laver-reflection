import LTF.TOP2.LanguageMergeStart

/-!
# Five fixed counterexamples on the original tape

The command whose sign is queried is the translation of the common
history formula, including the existential graph variable. Its actual
counterexample labels are read one at a time on the raw tape. Only
after the five choices do we project them to classes and insert K.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env)
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LTF.B.ArithGraph (Scoped conj mem holds_mem holds_conj)
open LTF.B.EmbeddingFormula (limit aboveOmega rankStage mapsTo)
open LTF.H6.Rank (aboveAt)
open LTF.H6.FiniteGraph (holds_maps)
open Compile (eval)
variable {M α : Type} [Ops M] {r : α → α → Prop}

def fixedTerms := Picks.fill [1,2,3,4,5] (pull Common.clauses.body) (fun _ => .num 0)

theorem first : fixedTerms 0 = .num 0 :=
  Picks.untouched [1,2,3,4,5] (pull Common.clauses.body) (fun _ => .num 0) 0 (by decide)

private theorem closeNames (xs : List Nat) (p : Fm) :
    pull (Picks.closeNames xs p) = Picks.closeNames xs (pull p) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [Picks.closeNames,B.ZFHelpers.exF,pull,ih]

private theorem sameFive {θ η : Nat → α}
    (a : θ 1 = η 1) (b : θ 2 = η 2) (c : θ 3 = η 3) (d : θ 4 = η 4) (e : θ 5 = η 5) :
    Holds r θ Common.clauses.body ↔ Holds r η Common.clauses.body := by
  simp only [Common.clauses,holds_conj,holds_limit,aboveAt,holds_mem,Common.holds_common,holds_maps]
  change (G.Limit r (θ 1) ∧ G.Limit r (θ 2) ∧
    (∃ w, r w (θ 1) ∧ ∀ i, r i w ↔ B.ArithGraph.InOmega r i) ∧ r (θ 1) (θ 2) ∧
    Common.SameHistory r (θ 1) (θ 2) (θ 3) (θ 4) ∧ H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4)) ↔ _
  rw [a,b,c,d,e]
  <;> rfl

private theorem readFields {w : Form 9} {π : M → α}
    (φ : Nat → Term 8) (σ : Fin 14 → M) (A : Atoms (signal w (env 6 σ)) π r)
    (rows : G.Rows r) (cuts : RangeCut.Five r)
    (binds : sat σ (Fixed.five φ))
    (body : Holds r (π ∘ eval φ (env 6 σ)) Common.clauses.body) :
    sat σ (Fixed.eight (levels w (φ 4))) := by
  obtain ⟨a,b,c,d,e⟩ := (Fixed.atFive φ σ).mp binds
  let θ := π ∘ names σ
  have h := (sameFive (r := r) (θ := π ∘ eval φ (env 6 σ)) (η := θ)
    (congrArg π a) (congrArg π b) (congrArg π c) (congrArg π d) (congrArg π e)).mp body
  have old := Common.eightAt rows cuts θ h
  change Holds r θ (conj (limit (m := 6) 1) (conj (limit 2) (conj (aboveOmega 1)
    (conj (mem 1 2) (conj (rankStage 1 3) (conj (rankStage 2 4)
      (conj (mem 3 4) (mapsTo 5 3 4)))))))).body at old
  simp only [holds_conj] at old
  obtain ⟨l,t,beyond,order,V,W,inside,graph⟩ := old
  let R := reading w (φ 4) (env 6 σ) A
  have read (p : Scoped 6) : sat σ (Top.part (levels w (φ 4)) 6 p) ↔ Holds r θ p.body :=
    R.part p σ θ rfl (fun _ => rfl)
  simp only [Fixed.eight,sat_and]
  exact ⟨(read (limit 1)).mpr l,(read (limit 2)).mpr t,(read (aboveOmega 1)).mpr beyond,
    (read (mem 1 2)).mpr order,(read (rankStage 1 3)).mpr V,(read (rankStage 2 4)).mpr W,
    (read (mem 3 4)).mpr inside,(read (mapsTo 5 3 4)).mpr graph⟩

variable [IsPA M]

private theorem chosenAt {v : M → Prop} {π : M → α} (A : Atoms v π r)
    (s : Traced v (fun k u => Equalities k u ∧ Signed k u (pull Common.goal)))
    (yes : v (address (pull Common.goal) Bill.origin)) (ρ : Fin 8 → M) :
    Holds r (π ∘ eval fixedTerms ρ) (pull Common.clauses.body) := by
  have both := Picks.appendHit (p := pull Common.goal) (θ := Bill.origin) s
    (fun _ _ g => g.2) yes
  have root : Traced v (Picks.Has Equalities Bill.origin (pull Common.goal)) :=
    both.map (fun _ _ g => ⟨g.1.1,g.2⟩)
  rw [Common.goal,closeNames] at root
  have steps := Picks.unpack [1,2,3,4,5] (pull Common.clauses.body) ρ (fun _ => .num 0) root
  exact A.positive (θ := eval fixedTerms ρ) (p := pull Common.clauses.body)
    (steps.map (fun _ _ g => g.2))

theorem Base.select {v : Form 9} {π : M → α} (L : Base r) (σ : Fin 14 → M)
    (A : Atoms (signal v (env 6 σ)) π r)
    (s : Traced (signal v (env 6 σ))
      (fun k u => Equalities k u ∧ Signed k u (pull Common.goal)))
    {ss : List Fm} (pay : PaidCuts L.mem (targets ss))
    (binds : sat σ (Fixed.five fixedTerms)) (upper : FullInput.Upper L.mem) :
    sat σ (Fixed.eight (levels (wrapper v) (fixedTerms 4))) := by
  have signed : Traced (signal v (env 6 σ)) (fun k u => Signed k u (pull Common.goal)) :=
    s.map (fun _ _ g => g.2)
  have yes := (A.holds (pull Common.goal) signed Bill.origin).mpr
    ((L.atPull Common.goal _).mpr
      ((FullInput.upperIff L.operations (diagonalCut pay) _).mpr upper))
  have body := (L.atPull Common.clauses.body (π ∘ eval fixedTerms (env 6 σ))).mp
    (chosenAt A s yes (env 6 σ))
  exact readFields fixedTerms σ (L.atoms A) L.operations (cuts ss pay).1 binds body

#print axioms first
#print axioms Base.select
end LTF.TOP2.Branch.Merge
