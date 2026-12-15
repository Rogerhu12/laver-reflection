import LTF.CHOICE.TapeCapture
import LTF.CHOICE.TapeInterpret
import LTF.RULES.KeyDegree
import LTF.RULES.KeySubstitution

/-! Reading a fresh raw substitution agrees with updating the original
assignment. Freshness concerns the formula being evaluated, so the
environment need not have a common external size bound. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.H6
open LTF.H6.Aliases (Adds)
open LTF.RULES.Key (Graph Index freeKey boundKey)
open LTF.LA2.Checker (Subst)
variable {s u v z e f d : M}
open LTF.DESCENT.World (Occurs)
open LTF.H6.Diagonal (Lookup)
open LTF.RULES.KeyDegree (Degree)

def Matches (s e i : M) := ∀ z, Lookup e i z → E s i (freeKey z)
def Aligned (s p e : M) := ∀ i, Occurs i p → Matches s e i

theorem matchesDef (s : M) : Definable₂ (Matches s) := by
  unfold Definable₂ Matches
  apply dp_all
  exact dp_imp (Assignment.dpLookup (dt_var 1) (dt_var 2) (dt_var 0))
    (app₂ (eqDef s) (dt_var 2) (dt_pair (dt_const (num 1)) (dt_var 0)))

theorem alignedDef (s : M) : Definable₂ (Aligned s) := by
  unfold Definable₂ Aligned
  apply dp_all
  exact dp_imp (app₂ occursDef (dt_var 0) (dt_var 1))
    (app₂ (matchesDef s) (dt_var 2) (dt_var 0))

theorem alignedExists (hs : Consistent s) (w : WF p) : ∃ e, Aligned s p e := by
  let P := fun n => ∃ e, ∀ i, lt i n → Matches s e i
  have d : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
      (app₂ (matchesDef s) (dt_var 1) (dt_var 0))
  suffices P p by
    obtain ⟨e,t⟩ := this
    exact ⟨e,fun i h => t i (freeNameSmall w h)⟩
  apply induction_on p d
  · exact ⟨num 0,fun i hi => (not_lt_zero i hi).elim⟩
  rintro n ⟨e,t⟩
  obtain ⟨z,_,eq⟩ := highAlias hs n n
  obtain ⟨f,step⟩ := Assignment.replaceName n z e
  refine ⟨f,?_⟩
  intro i h a g
  rcases lt_succ.mp h with hi | rfl
  · exact t i hi a ((RULES.SubstitutionEnv.away step (neHigh hi)).mp g)
  rw [Diagonal.unique g step.1]
  exact eq.symm hs

theorem Aligned.renamed (h : Aligned s (universal x p) e)
    (w : WF p) (ne : x ≠ y) (sub : Subst x y p q)
    (step : Assignment.Change e y z f) (aliasEq : E s y (freeKey z)) : Aligned s q f := by
  intro i hit a r
  by_cases atY : i = y
  · subst i
    rw [Diagonal.unique r step.1]
    exact aliasEq
  have away : x ≠ i := by
    intro eq
    subst i
    exact absentNotFree (substAbsent ne w sub) hit
  exact h i (freeAll away (oldOccurrence w sub atY hit)) a
    ((RULES.SubstitutionEnv.away step atY).mp r)

theorem T.renamed (s : M) (w : WF p) (high : le p y) (sub : Subst x y p q)
    (step : Assignment.Change e x z f) (aliasStep : Assignment.Change e y z u) :
    T s p f ↔ T s q u := by
  obtain ⟨v,edit⟩ := Assignment.replaceName x z u
  have same : RULES.Key.Reads (num 0) p f v := by
    intro i _ h r
    by_cases atX : i = x
    · subst i
      exact ⟨fun g => Diagonal.unique step.1 g ▸ edit.1,
        fun g => Diagonal.unique edit.1 g ▸ step.1⟩
    have off := neHigh (lt_of_lt_of_le (freeNameSmall w h) high)
    exact (RULES.SubstitutionEnv.away step atX).trans
      (((RULES.SubstitutionEnv.away edit atX).trans
        (RULES.SubstitutionEnv.away aliasStep off)).symm)
  obtain ⟨a,g⟩ := RULES.Key.total f p (num 0)
  obtain ⟨b,k⟩ := RULES.Key.total v p (num 0)
  obtain ⟨c,r⟩ := RULES.Key.total u q (num 0)
  have ab := RULES.Key.agreement w (fun _ => Iff.rfl) same g k
  have bc := RULES.Key.substituted w (safeHigh x w high) sub ⟨z,aliasStep.1,edit⟩ k r
  rw [atKey s g,atKey s r,ab,bc]

#print axioms alignedExists
#print axioms T.renamed
end LTF.CHOICE.Henkin
