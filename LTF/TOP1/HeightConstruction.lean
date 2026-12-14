import LTF.TOP1.RankRecursion

/-! T1-R: a rank-calibration criterion for the real Stage test.
The intended new names have a rank label, and the stage-name row is
a cut by that label. It is enough to check the rank of each member
and cofinality of those ranks. In particular one must not treat the
rows of rank symbols as arbitrary new atoms or replace the full
ambient subset test by a bounded one. -/
namespace LTF.TOP1
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.Rank (Rule Stage SubsetOf)
open LTF.H6.FiniteGraph (FunctionOn)
variable {α : Type} {r : α → α → Prop} {ρ : α → α}

structure Heights (r : α → α → Prop) (ρ : α → α) : Prop where
  decreases : ∀ x z, r z x → r (ρ z) (ρ x)
  minimal : ∀ x i, G.Ordinal r i →
    (∀ z, r z x → r (ρ z) i) → ρ x = i ∨ r (ρ x) i

/-- The second condition can be verified by a cofinal member of
the row, without recursion over any externally well-founded order. -/
theorem heightsOfCofinal
    (decreases : ∀ x z, r z x → r (ρ z) (ρ x))
    (ord : ∀ x, G.Ordinal r (ρ x))
    (cmp : ∀ i j, G.Ordinal r i → G.Ordinal r j →
      i = j ∨ r i j ∨ r j i)
    (ir : ∀ i, ¬ r i i)
    (cofinal : ∀ x i, G.Ordinal r i → r i (ρ x) →
      ∃ z, r z x ∧ (ρ z = i ∨ r i (ρ z))) : Heights r ρ := by
  refine ⟨decreases,?_⟩
  intro x i oi below
  rcases cmp (ρ x) i (ord x) oi with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · obtain ⟨z,hz,ge⟩ := cofinal x i oi gt
    have small := below z hz
    rcases ge with eq | edge
    · rw [eq] at small
      exact (ir i small).elim
    · exact (ir i (oi.1 (ρ z) small i edge)).elim

/-- A set graph of rank cuts. Neither the power recursion nor the
rankStage statement is among these inputs. -/
structure HistoryView (r : α → α → Prop) (ρ : α → α) (H D : α) : Prop where
  graph : FunctionOn r H D
  view : ∀ i A, Entry r H i A → ∀ x, r x A ↔ r (ρ x) i

theorem entryIndex {H D i A : α} (g : FunctionOn r H D)
    (e : Entry r H i A) : r i D := by
  obtain ⟨p,hp,ep⟩ := e
  obtain ⟨k,C,hk,hq⟩ := g.1 p hp
  have eq := (G.op_unique (r := r) ep hq).1
  exact eq.symm ▸ hk

theorem HistoryView.rules {H D : α} (v : HistoryView r ρ H D)
    (h : Heights r ρ) (ord : ∀ i, r i D → G.Ordinal r i)
    (closed : G.Closed r D) :
    ∀ i A, Entry r H i A → Rule r H i A := by
  intro i A e x
  have id := entryIndex v.graph e
  have oi := ord i id
  constructor
  · intro hx
    have ri := (v.view i A e x).mp hx
    obtain ⟨B,eb,_⟩ := v.graph.2 (ρ x) (closed i id (ρ x) ri)
    exact ⟨ρ x,B,ri,eb,fun z hz =>
      (v.view (ρ x) B eb z).mpr (h.decreases x z hz)⟩
  · rintro ⟨j,B,ji,eb,s⟩
    have oj := ord j (closed i id j ji)
    have small := h.minimal x j oj (fun z hz => (v.view j B eb z).mp (s z hz))
    apply (v.view i A e x).mpr
    rcases small with eq | below
    · exact eq.symm ▸ ji
    · exact oi.1 j ji (ρ x) below

theorem HistoryView.stage {H D a V : α} (v : HistoryView r ρ H D)
    (h : Heights r ρ) (oa : G.Ordinal r a)
    (succ : LTF.B.IsSucc r a D) (last : Entry r H a V) :
    Stage r a V := by
  have closed : G.Closed r D := by
    intro i id z zi
    rcases (succ i).mp id with ia | eq
    · exact (succ z).mpr (.inl (oa.1 i ia z zi))
    · subst i
      exact (succ z).mpr (.inl zi)
  have ord (i : α) (id : r i D) : G.Ordinal r i := by
    rcases (succ i).mp id with ia | eq
    · exact G.Ordinal.down oa ia
    · exact eq.symm ▸ oa
  exact ⟨D,H,succ,v.graph,last,v.rules h ord closed⟩

/-- A cut of a calibrated history is itself calibrated; in
particular the smaller history uses the same rank labels and
the same actual stage values. -/
theorem HistoryView.cut {H D E K : α} (v : HistoryView r ρ H D)
    (small : ∀ i, r i E → r i D) (c : HistoryCut r H E K) :
    HistoryView r ρ K E := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((c p).mp hp).2
  · intro i ie
    obtain ⟨A,ea,u⟩ := v.graph.2 i (small i ie)
    exact ⟨A,(cutEntry c).mpr ⟨ea,ie⟩,
      fun B eb => u B ((cutEntry c).mp eb).1⟩
  · intro i A e x
    exact v.view i A ((cutEntry c).mp e).1 x

/-- The two original rank statements on one pair of witnesses.
Only a single large set graph and its explicit cut are needed. -/
theorem pairedStages {H D E K l u V W : α}
    (v : HistoryView r ρ H D) (h : Heights r ρ)
    (ou : G.Ordinal r u) (lu : r l u)
    (sd : LTF.B.IsSucc r u D) (se : LTF.B.IsSucc r l E)
    (c : HistoryCut r H E K)
    (ev : Entry r H l V) (ew : Entry r H u W) :
    Stage r l V ∧ Stage r u W := by
  have small (i : α) (ie : r i E) : r i D := by
    rcases (se i).mp ie with il | eq
    · exact (sd i).mpr (.inl (ou.1 l lu i il))
    · subst i
      exact (sd l).mpr (.inl lu)
  exact ⟨(v.cut small c).stage h (G.Ordinal.down ou lu) se
      ((cutEntry c).mpr ⟨ev,(se l).mpr (.inr rfl)⟩),
    v.stage h ou sd ew⟩

open LTF.B.EmbeddingFormula (rankStage)
open LTF.B.Fm (Holds)

/-- Use the actual checker template, including its full subset
quantifier and its two existential graph witnesses. -/
theorem rankTemplate {m : Nat} {s : Nat → α} {H D : α}
    (v : HistoryView r ρ H D) (h : Heights r ρ)
    (i A : Fin m) (oi : G.Ordinal r (s i))
    (sd : LTF.B.IsSucc r (s i) D) (e : Entry r H (s i) (s A)) :
    Holds r s (rankStage i A).body :=
  (LTF.H6.Rank.stageAt i A).mpr (v.stage h oi sd e)

#print axioms heightsOfCofinal
#print axioms HistoryView.rules
#print axioms HistoryView.stage
#print axioms pairedStages
#print axioms rankTemplate
end LTF.TOP1
