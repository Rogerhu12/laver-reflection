import LTF.SUPPLY.OutputInvert

/-! The output variable is written explicitly in every term graph.
It is recoverable even when depth and work-name counters differ. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M] [IsPA M]

private theorem twoFields {i j p q r u v w : M}
    (h : twoAt i p q r = twoAt j u v w) : p = u ∧ q = v ∧ r = w := by
  have e := conjInj (someInj (someInj h).2).2
  have f := conjInj e.2
  exact ⟨e.1,f.1,f.2⟩

private theorem successorName {i j z w p q : M}
    (h : Internal.succAt i z p = Internal.succAt j w q) : z = w :=
  (locInj (locInj (conjInj (someInj h).2).2).2).1

private theorem operationName {o r : Op} {i j z w p q u v : M}
    (h : operation o i z p q = operation r j w u v) : z = w :=
  (locInj (locInj (locInj (twoFields h).2.2).2).2).1

theorem outputName {c d j z p c' d' j' z' : M}
    (h : Derived program (termRow c d j z p))
    (g : Derived program (termRow c' d' j' z' p)) : z = z' := by
  cases invertTerm h with
  | var i l depth out =>
    cases invertTerm g with
    | var k m depth' other => exact (binInj (out.symm.trans other)).2
    | zero other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (out.symm.trans other)).elim
    | succ a q child other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (out.symm.trans other)).elim
    | op o a b q r left right other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (out.symm.trans other)).elim
  | zero out =>
    cases invertTerm g with
    | var k m depth other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (other.symm.trans out)).elim
    | zero other => exact (locInj (out.symm.trans other)).1
    | succ a q child other =>
      exact (high_ne_zero j' (someInj (out.symm.trans other)).1.symm).elim
    | op o a b q r left right other =>
      exact (high_ne_zero j' (someInj (out.symm.trans other)).1.symm).elim
  | succ a q child out =>
    cases invertTerm g with
    | var k m depth other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (other.symm.trans out)).elim
    | zero other =>
      exact (high_ne_zero j (someInj (out.symm.trans other)).1).elim
    | succ b r child' other => exact successorName (out.symm.trans other)
    | op o b c r s left right other =>
      exact (conj_ne_some _ _ _ _ (someInj (out.symm.trans other)).2).elim
  | op o a b q r left right out =>
    cases invertTerm g with
    | var k m depth other =>
      exact (bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
        (other.symm.trans out)).elim
    | zero other =>
      exact (high_ne_zero j (someInj (out.symm.trans other)).1).elim
    | succ c s child other =>
      exact (conj_ne_some _ _ _ _ (someInj (other.symm.trans out)).2).elim
    | op s c e u v left' right' other => exact operationName (out.symm.trans other)

#print axioms outputName
end LTF.SUPPLY.Output
