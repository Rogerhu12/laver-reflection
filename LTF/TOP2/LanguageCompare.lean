import LTF.TOP2.LanguageSeparation

/-!
# Comparing the actual source and target rank histories

A first disagreement is selected at an internal index of the target.
Only one direction of inclusion is needed at each index. This suffices
for the source level itself to be a member of the target by the full
subset test, with no extensionality or identity of the two graphs.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds setAt)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (subset)
open LTF.H6.Rank (Stage Rule SubsetOf subsetAt)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}
variable {l t V W H K : α}

namespace RankComparison

def Difference (r : α → α → Prop) (H K i : α) :=
  ∃ A B, Entry r H i A ∧ Entry r K i B ∧ ¬ SubsetOf r A B

/-- The separation variable is the index. The two history parameters
remain in slots 1 and 2 under the existential stage-value binders. -/
def matrix : Scoped 3 :=
  let A := u (fresh 3)
  let B := fresh 4
  existsF (existsF (conj (entry (u₂ (1 : Fin 3)) (u₂ (0 : Fin 3)) A)
    (conj (entry (u₂ (2 : Fin 3)) (u₂ (0 : Fin 3)) B) (neg (subset A B)))))

theorem holds_matrix : Holds r θ matrix.body ↔ Difference r (θ 1) (θ 2) (θ 0) := by
  have hn {m : Nat} (s : Nat → α) (p : Scoped m) :
      Holds r s (neg p).body ↔ ¬ Holds r s p.body := Iff.rfl
  simp only [matrix,holds_ex,holds_conj,holds_entry,hn,subsetAt,u₂,
    read_new,read_old,Difference]
  <;> rfl

theorem differenceRow (sep : B.Valid r (B.ZAx.sep matrix.body).form) (H K t : α) :
    G.Row r (fun i => r i t ∧ Difference r H K i) := by
  let env := fun j : Nat => if j = 1 then H else K
  obtain ⟨D,h⟩ := separate sep env t
  exact ⟨D,fun i => (h i).trans
    (and_congr Iff.rfl (holds_matrix (r := r) (θ := setAt env 0 i)))⟩

theorem minimalOfFoundation (fd : B.Valid r B.ZAx.foundation.form)
    (D : α) (ne : ∃ i, r i D) : ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D := by
  obtain ⟨i,hi⟩ := ne
  let s := setAt (fun _ => D) 0 D
  have nonempty : ¬ Holds r s (B.emptyAt 0) :=
    fun h => (B.holds_emptyAt 0).mp h i hi
  have hd : Holds r s (B.ZFHelpers.exF 1 (B.ZFHelpers.andF (.mem 1 0)
      (.all 2 (.imp (.mem 2 1) (.neg (.mem 2 0)))))) :=
    fd (fun _ => D) D nonempty
  rw [B.holds_exF] at hd
  obtain ⟨j,hj⟩ := hd
  rw [B.holds_andF] at hj
  exact ⟨j,hj.1,hj.2⟩

/-- No comparison of external ordinal ranks is used. Minimality is
required only for the separated set of disagreements on this target. -/
theorem included (tr : G.Closed r t)
    (left : ∀ i A, Entry r H i A → Rule r H i A)
    (right : ∀ i B, Entry r K i B → Rule r K i B)
    (total : ∀ i, r i t → ∃ B, Entry r K i B)
    (row : G.Row r (fun i => r i t ∧ Difference r H K i))
    (minimal : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D)
    {i A B : α} (hi : r i t) (ha : Entry r H i A) (hb : Entry r K i B) :
    SubsetOf r A B := by
  obtain ⟨D,hd⟩ := row
  apply Classical.byContradiction
  intro bad
  have hit := (hd i).mpr ⟨hi,A,B,ha,hb,bad⟩
  obtain ⟨j,hj,first⟩ := minimal D ⟨i,hit⟩
  obtain ⟨jt,X,Y,hx,hy,miss⟩ := (hd j).mp hj
  apply miss
  intro z hz
  obtain ⟨k,C,kj,hc,sub⟩ := (left j X hx z).mp hz
  have kt := tr j jt k kj
  obtain ⟨E,he⟩ := total k kt
  have ce : SubsetOf r C E := by
    apply Classical.byContradiction
    exact fun no => first k kj ((hd k).mpr ⟨kt,C,E,hc,he,no⟩)
  exact (right j Y hy z).mpr ⟨k,E,kj,he,fun u hu => ce u (sub u hu)⟩

end RankComparison

/-- The fact that V is available in W follows from the two histories
and their ordered indices. The only extra row is a single fixed cut. -/
theorem rankMember (tr : G.Closed r t) (lt : r l t)
    (src : Stage r l V) (dst : Stage r t W)
    (sep : B.Valid r (B.ZAx.sep RankComparison.matrix.body).form)
    (minimal : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D) : r V W := by
  obtain ⟨_,H,_,_,hv,left⟩ := src
  obtain ⟨_,K,succ,graph,hw,right⟩ := dst
  have total (i : α) (hi : r i t) : ∃ B, Entry r K i B := by
    obtain ⟨B,b,_⟩ := graph.2 i ((succ i).mpr (.inl hi))
    exact ⟨B,b⟩
  obtain ⟨B,eb⟩ := total l lt
  exact (right t W hw V).mpr ⟨l,B,lt,eb,RankComparison.included tr left right total
    (RankComparison.differenceRow sep H K t) minimal lt hv eb⟩

theorem rankMemberOfFoundation (lim : G.Limit r t) (lt : r l t)
    (src : Stage r l V) (dst : Stage r t W)
    (sep : B.Valid r (B.ZAx.sep RankComparison.matrix.body).form)
    (fd : B.Valid r B.ZAx.foundation.form) : r V W :=
  rankMember lim.1.1 lt src dst sep (RankComparison.minimalOfFoundation fd)

#print axioms RankComparison.included
#print axioms rankMember
#print axioms rankMemberOfFoundation
end LTF.TOP2
