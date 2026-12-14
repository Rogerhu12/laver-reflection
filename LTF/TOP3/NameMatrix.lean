import LTF.TOP3.NameTerms

/-! Verification at matrix heads. A positive or negative answer
always refers to the very formula in the supplied Horn row. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}
variable {J : Setup T η H ℓ X n r}

open LTF.I.Translate.Internal (relationAt botCode allAt exAt)
private theorem confirm (cell : Cell x a P)
    (h : Claim J.chain.series J.base r J.high d a p P) :
    Large (Force x a (Holds x a)) ∧ Claim J.chain.series J.base r J.high d a p (Holds x a) :=
  ⟨cell.canonical.1,(propext cell.truth.symm) ▸ h⟩

theorem termEq (l : TermOK J x d (S (S d)) (high d) p)
    (r : TermOK J y d (S (S d)) (high (S d)) q) :
    MatrixOK J (node 6 x y) d (relationAt 0 d p q) := by
  intro a da
  obtain ⟨v,ev,gv⟩ := l a da (leftFresh (le_refl _))
  obtain ⟨w,ew,gw⟩ := r a da (rightFresh (le_refl _))
  exact confirm (J := J) (eqCell ev ew) (equalityClaim J.read J.high J.logic J.growth gv gw)

theorem termLt (l : TermOK J x d (S (S d)) (high d) p)
    (r : TermOK J y d (S (S d)) (high (S d)) q) :
    MatrixOK J (node 7 x y) d (relationAt 1 d p q) := by
  intro a da
  obtain ⟨v,ev,gv⟩ := l a da (leftFresh (le_refl _))
  obtain ⟨w,ew,gw⟩ := r a da (rightFresh (le_refl _))
  exact confirm (J := J) (ltCell ev ew) (membershipClaim J.read J.high J.logic J.growth gv gw)

theorem matrixBot (d : M) : MatrixOK J (node 10 (num 0) (num 0)) d (botCode M) := by
  intro a _
  exact confirm (J := J) (bot a) (falseClaim J.high J.logic d a)

theorem MatrixOK.imp (l : MatrixOK J x d p) (r : MatrixOK J y d q) :
    MatrixOK J (node 8 x y) d (bin 3 p q) := by
  intro a da
  obtain ⟨cl,gl⟩ := l a da
  obtain ⟨cr,gr⟩ := r a da
  exact confirm (J := J) (impCell (available cl) (available cr))
    (impClaim J.high J.logic gl gr)

theorem MatrixOK.both (l : MatrixOK J x d p) (r : MatrixOK J y d q) :
    MatrixOK J (node 9 x y) d (Command.conj p q) := by
  intro a da
  obtain ⟨cl,gl⟩ := l a da
  obtain ⟨cr,gr⟩ := r a da
  exact confirm (J := J) (conjCell (available cl) (available cr))
    (bothClaim J.high J.logic gl gr)

theorem matrixAll (l : TermOK J x d (S (S d)) (high (S d)) p)
    (r : MatrixOK J y (S d) q) : MatrixOK J (node 11 x y) d (allAt d p q) := by
  intro a da
  obtain ⟨v,ev,g⟩ := l a da (rightFresh (le_refl _))
  have children := fun i => r _ (drops_next i da)
  apply confirm (J := J) (allCell ev fun i => available (children i).1)
  exact universalClaim J.read J.high J.logic J.one J.growth g (fun i => (children i).2)

theorem matrixEx (l : TermOK J x d (S (S d)) (high (S d)) p)
    (r : MatrixOK J y (S d) q) : MatrixOK J (node 12 x y) d (exAt d p q) := by
  intro a da
  obtain ⟨v,ev,g⟩ := l a da (rightFresh (le_refl _))
  have children := fun i => r _ (drops_next i da)
  apply confirm (J := J) (exCell ev fun i => available (children i).1)
  exact existentialClaim J.read J.high J.logic J.one J.growth g (fun i => (children i).2)

#print axioms matrixAll
#print axioms matrixEx
end LTF.TOP3.Command.Names.Decode
