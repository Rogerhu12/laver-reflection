import LTF.DESCENT.World

/-! The free-name lemma holds for the actual test on the raw matrix,
not just for matrices constructed from external Lean syntax. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.B.HeadCheck LTF.H6
open LTF.RULES LTF.RULES.RawTree
open LTF.LA2.Checker (WF Absent)

variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {c i j : M}

def Occurs (i c : M) := Runs B.Raw.free (pair i c) (num 1)

theorem agree (h : WF c) (e f : M)
    (same : ∀ k, Occurs k c → w.value e k = w.value f k) :
    w.holds c e ↔ w.holds c f := by
  let P := fun q => ∀ e f, (∀ k, Occurs k q → w.value e k = w.value f k) →
    (w.holds q e ↔ w.holds q f)
  have d : Definable P := by
    unfold Definable P Occurs
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_all
      apply dp_imp
      · apply app₂ (RawRec.runDef _) <;> first | apply dt_pair <;> apply dt_var | apply dt_const
      apply w.dpSame <;> apply dt_var
    apply dp_iff <;> apply app₂ w.defined <;> apply dt_var
  suffices P c from this e f same
  apply onFormula P d _ _ _ _ _ h
  · intro i j e f g
    rw [w.eqAt,w.eqAt,g i (freeEqLeft i j),g j (freeEqRight j i)]
  · intro i j e f g
    rw [w.memAt,w.memAt,g i (freeMemLeft i j),g j (freeMemRight j i)]
  · intro a _ ih e f g
    rw [w.negAt,w.negAt]
    exact not_congr (ih e f fun _ h => g _ (freeNeg h))
  · intro a b _ _ ih jh e f g
    rw [w.impAt,w.impAt,ih e f (fun k hk => g k (freeImpIff.mpr (.inl hk))),
      jh e f (fun k hk => g k (freeImpIff.mpr (.inr hk)))]
  intro i a _ ih e f g
  rw [w.allAt,w.allAt]
  apply forall_congr'
  intro x
  apply ih
  intro k hk
  by_cases r : k = i
  · subst k
    rw [w.here,w.here]
  rw [w.other e x r,w.other f x r]
  exact g _ (freeAllIff.mpr ⟨Ne.symm r,hk⟩)

theorem ignore (h : WF c) (off : Absent i c) (e : M) (x : X) :
    w.holds c (w.put e i x) ↔ w.holds c e := by
  apply w.agree h
  intro k hk
  have r : k ≠ i := by
    rintro rfl
    exact absentNotFree off hk
  exact w.other e x r

theorem overwrite (h : WF c) (e i : M) (x y : X) :
    w.holds c (w.put (w.put e i x) i y) ↔ w.holds c (w.put e i y) := by
  apply w.agree h
  intro k _
  by_cases r : k = i
  · subst k
    rw [w.here,w.here]
  rw [w.other _ _ r,w.other _ _ r,w.other _ _ r]

theorem swap (h : WF c) (ne : i ≠ j) (e : M) (x y : X) :
    w.holds c (w.put (w.put e i x) j y) ↔ w.holds c (w.put (w.put e j y) i x) := by
  apply w.agree h
  intro k _
  by_cases r : k = i
  · subst k
    rw [w.other _ _ ne,w.here,w.here]
  by_cases s : k = j
  · subst k
    rw [w.here,w.other _ _ r,w.here]
  rw [w.other _ _ s,w.other _ _ r,w.other _ _ r,w.other _ _ s]

end LTF.DESCENT.World
