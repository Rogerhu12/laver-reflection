import LTF.CHOICE.TapeAligned

/-! The truth lemma at an assignment agreeing with the original names.
Induction uses the structural degree, which also decreases across actual
raw instances of nonstandard universal formulas. -/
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

def Correct (s r : M) := ∀ p e, WF p → Degree p r → Aligned s p e → (V s p ↔ T s p e)

theorem correctDef (s : M) : Definable (Correct s) := by
  unfold Definable Correct
  apply dp_all
  apply dp_all
  apply dp_imp (app₁ RULES.NormImages.wfDefined (dt_var 1))
  apply dp_imp (app₂ RULES.KeyDegree.defined (dt_var 1) (dt_var 2))
  apply dp_imp (app₂ (alignedDef s) (dt_var 1) (dt_var 0))
  exact dp_iff (app₁ (theoryDef s) (dt_var 1)) (app₂ (truthDef s) (dt_var 1) (dt_var 0))

private theorem instanceAt (ih : ∀ t, lt t r → Correct s t)
    (w : WF p) (degree : Degree (universal x p) r)
    (compatible : Aligned s (universal x p) e)
    (high : lt (universal x p) y) (aliasEq : E s y (freeKey z)) (sub : Subst x y p q)
    (step : Assignment.Change e x z f) : V s q ↔ T s p f := by
  have bound := le_of_lt (lt_trans (right_lt 4 x p) high)
  have ne := neHigh (lt_trans (left_lt 4 x p) high)
  obtain ⟨u,edit⟩ := Assignment.replaceName y z e
  have ready := compatible.renamed w ne sub edit aliasEq
  obtain ⟨t,g⟩ := RULES.KeyDegree.total q
  have lt := RULES.KeyDegree.substitutedBelow w (safeHigh x w bound) sub degree g
  exact (ih t lt q u (substWF w sub) g ready).trans (T.renamed s w bound sub step edit).symm

private theorem binder (hs : Consistent s) (ih : ∀ t, lt t r → Correct s t)
    (w : WF p) (degree : Degree (universal x p) r)
    (compatible : Aligned s (universal x p) e) :
    V s (universal x p) ↔ T s (universal x p) e := by
  rw [T.all hs w]
  constructor
  · intro pos z f step
    obtain ⟨m,high,eq⟩ := highAlias hs (freeKey z) (universal x p)
    have ne := neHigh (lt_trans (left_lt 4 x p) high)
    have bound := le_of_lt (lt_trans (right_lt 4 x p) high)
    obtain ⟨q,sub,rename⟩ := renameFresh w ne bound
    exact (instanceAt ih w degree compatible high eq sub step).mp
      (pos.instantiate w rename.1 rename.2.2.1)
  intro good
  apply Classical.byContradiction
  intro miss
  obtain ⟨z,q,high,sub,no⟩ := V.counterexample hs w miss
  obtain ⟨f,step⟩ := Assignment.replaceName x z e
  exact no ((instanceAt ih w degree compatible high (E.refl hs _) sub step).mpr
    (good z f step))

theorem correct (hs : Consistent s) (r : M) : Correct s r := by
  apply strong_induction_on r (correctDef s)
  intro n ih p e w g h
  obtain ⟨i,j,kind⟩ := wfCases w
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨x,l⟩ := Diagonal.existsLookup e i
    obtain ⟨y,r⟩ := Diagonal.existsLookup e j
    exact (E.respects hs (h i (freeEqLeft i j) x l) (h j (freeEqRight j i) y r)).trans
      (T.eq s l r).symm
  · obtain ⟨x,l⟩ := Diagonal.existsLookup e i
    obtain ⟨y,r⟩ := Diagonal.existsLookup e j
    exact (R.respects hs (h i (freeMemLeft i j) x l) (h j (freeMemRight j i) y r)).trans
      (T.mem s l r).symm
  · obtain ⟨m,d,t⟩ := RULES.KeyDegree.negative g
    have neg := ih m t i e wi d (fun k u => h k (freeNeg u))
    exact (V.neg hs wi).trans ((not_congr neg).trans (T.neg hs wi e).symm)
  · obtain ⟨m,l,di,dj,mi,lj⟩ := RULES.KeyDegree.implication g
    have left := ih m mi i e wi di (fun k u => h k (freeImpLeft u))
    have right := ih l lj j e wj dj (fun k u => h k (freeImpRight u))
    exact (V.imp hs wi wj).trans
      ((imp_congr left right).trans (T.imp hs wi wj e).symm)
  exact binder hs ih wj g h

theorem truthLemma (hs : Consistent s) (w : WF p) (h : Aligned s p e) :
    V s p ↔ T s p e := by
  obtain ⟨r,g⟩ := RULES.KeyDegree.total p
  exact correct hs r p e w g h

theorem refute (w : WF p) (h : ¬ Built p) :
    ¬ (table (negConsistent w h)).raw.Valid p := by
  let hs := negConsistent w h
  obtain ⟨e,a⟩ := alignedExists hs w
  intro all
  have pos := (truthLemma hs w a).mpr ((atWF hs w e).mp (all e))
  exact pos.exclude (seed hs) hs

#print axioms truthLemma
#print axioms refute
end LTF.CHOICE.Henkin
