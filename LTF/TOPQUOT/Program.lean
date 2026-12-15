import LTF.TOPQUOT.Template

/-! The binary substitution procedure is a single program in the
arithmetic language. Its evaluation is proved for arbitrary model inputs. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.B.HeadCheck LTF.RULES
open LTF.B.Raw (A)
open LTF.B.Raw.ZACode

def placeA (a : Nat) (i q : A) : A :=
  .ite i (.lit a) q (exA (.lit a) (andA (eqA (.lit a) i) q))

def Binary.program (t : Binary) (i j : A) : A :=
  .ite j (.lit 0) (placeA 1 i (.lit t.reverse.code))
    (placeA 0 i (placeA 1 j (.lit t.direct.code)))

theorem runPlace (a : Nat) {i q : A} {p x y : M} (hi : Runs i p x) (hq : Runs q p y) :
    Runs (placeA a i q) p (place (num a) x y) := by
  refine RawRun.ifIff.mpr ⟨_,hi,num a,runOne,?_⟩
  unfold place
  split
  · next h => exact Or.inl ⟨h,hq⟩
  next h => exact Or.inr ⟨h,runSome runOne (runConj (runEqual runOne hi) hq)⟩

theorem Binary.run (t : Binary) {i j : A} {p x y : M} (hi : Runs i p x) (hj : Runs j p y) :
    Runs (t.program i j) p (t.applyAt x y) := by
  refine RawRun.ifIff.mpr ⟨_,hj,num 0,runOne,?_⟩
  unfold applyAt
  split
  · next h => exact Or.inl ⟨h,runPlace 1 hi runOne⟩
  next h => exact Or.inr ⟨h,runPlace 0 hi (runPlace 1 hj runOne)⟩

#print axioms Binary.run
end LTF.TOPQUOT
