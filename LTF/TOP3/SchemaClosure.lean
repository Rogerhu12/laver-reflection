import LTF.TOP3.GameDomain
import LTF.TOP3.PriorLiteral

/-! T3-R. Read the universal closure and all parameters of an
ordinary separation or replacement line in the very same bottom
structure. No assumption is made that the proof tape is standard. -/
namespace LTF.TOP3.High.Schema
open LTF.A.Model LTF.H6
open LTF.B (Fm ZAx)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (bindBelow close span above exF andF)
open LTF.TOP3.Signs (Base Env beta)
variable {M : Type} [Ops M] [IsPA M] {p : Fm}

private theorem boundAt (p : Fm) (θ η : Env M) (n : Nat)
    (h : Fm.Holds rel θ (bindBelow p n))
    (agree : ∀ i, n ≤ i → p.free i = true → θ i = η i) : Fm.Holds rel η p := by
  induction n generalizing θ with
  | zero =>
    exact (Fm.holds_congr p (fun i => agree i (Nat.zero_le _))).mp h
  | succ n ih =>
    rw [bindBelow] at h
    split at h
    · rw [Fm.Holds] at h
      apply ih _ (h (η n))
      intro i hi f
      by_cases eq : i = n
      · simp [setAt,eq]
      · simpa [setAt,eq] using agree i (by omega) f
    · rename_i notFree
      apply ih _ h
      intro i hi f
      by_cases eq : i = n
      · subst i
        exact (notFree f).elim
      · exact agree i (by omega) f

theorem unclose (h : Pieces.Good (num (close p).code : M)) (η : Env M) : Fm.Holds rel η p := by
  let o : Base M := ⟨num 1,Assignment.defaultDomain _⟩
  have matchE : Readback.Matches (num 0) (fun _ => o) :=
    fun i => Assignment.nilValue (num i)
  have answer := (Free.Sound.soundBoth (close p) matchE).1
    (h _ (Assignment.admissibleNil (Assignment.defaultDomain _)))
  apply boundAt p (fun _ => o) η (span p) answer
  intro i hi yes
  rw [above hi] at yes
  contradiction

theorem ignoreHigh (θ : Env M) (p : Fm) (i : Nat) (x : Base M) (hi : span p ≤ i) :
    Fm.Holds rel (setAt θ i x) p ↔ Fm.Holds rel θ p := by
  apply Fm.holds_congr
  intro j hj
  have ne : j ≠ i := by
    rintro rfl
    rw [above hi] at hj
    contradiction
  simp [setAt,ne]

theorem exH (θ : Env M) (i : Nat) (p : Fm) :
    Fm.Holds rel θ (exF i p) ↔ ∃ x, Fm.Holds rel (setAt θ i x) p := by
  simp only [exF,Fm.Holds,Classical.not_forall,Classical.not_not]

theorem andH (θ : Env M) (p q : Fm) :
    Fm.Holds rel θ (andF p q) ↔ (Fm.Holds rel θ p ∧ Fm.Holds rel θ q) := by
  simp only [andF,Fm.Holds]
  grind

theorem separation (h : Pieces.Good (num (ZAx.sep p).form.code : M))
    (η : Env M) (A : Base M) :
    ∃ B : Base M, ∀ x : Base M, rel x B ↔ rel x A ∧ Fm.Holds rel (setAt η 0 x) p := by
  have g := unclose (p := B.ZFHelpers.separation p) h η
  let a := span p + 2
  let b := a + 1
  let θ := setAt η a A
  rw [B.ZFHelpers.separation,Fm.Holds] at g
  obtain ⟨Y,hy⟩ := (exH ..).mp (g A)
  rw [Fm.Holds] at hy
  refine ⟨Y,fun x => ?_⟩
  have body := (B.holds_iffF ..).mp (hy x)
  rw [andH] at body
  have peq : Fm.Holds rel (setAt (setAt θ b Y) 0 x) p ↔ Fm.Holds rel (setAt η 0 x) p := by
    apply Fm.holds_congr
    intro j hj
    have lo : j < span p := by
      apply Nat.lt_of_not_ge
      intro hi
      rw [above hi] at hj
      contradiction
    have ne : j ≠ a := by unfold a; omega
    have ne' : j ≠ b := by unfold b a; omega
    simp [setAt,θ,ne,ne']
  change Fm.Holds rel (setAt (setAt θ b Y) 0 x) (.mem 0 b) ↔
    Fm.Holds rel (setAt (setAt θ b Y) 0 x) (.mem 0 a) ∧ _ at body
  rw [peq] at body
  have na : a ≠ 0 := by unfold a; omega
  have nb : b ≠ 0 := by unfold b; omega
  have neq : a ≠ b := by unfold b; omega
  simpa only [Fm.Holds,setAt,θ,na,nb,neq,↓reduceIte] using body

#print axioms unclose
#print axioms separation
end LTF.TOP3.High.Schema
