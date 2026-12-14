import LTF.TOP3.PayTerms
import LTF.A.FormationInduction

/-! T3-R. A row and a strategy for every internally formed bounded
matrix, at every assignment. The induction follows the very same
recognition test as the arithmetic instance graph. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source

private theorem confirm (cell : Cell x a P) (h : Claim d a p P) :
    Large (Force x a (Holds x a)) ∧ Claim d a p (Holds x a) :=
  ⟨cell.canonical.1,(propext cell.truth.symm) ▸ h⟩

theorem termEq (l : TermOK x d) (r : TermOK y d) : MatrixOK (node 6 x y) d := by
  obtain ⟨p,pr,hp⟩ := l _ _ (leftFresh (le_refl _))
  obtain ⟨q,qr,hq⟩ := r _ _ (rightFresh (le_refl _))
  refine ⟨_,Rows.eqRow pr qr,?_⟩
  intro a da
  obtain ⟨v,ev,gv⟩ := hp a da
  obtain ⟨w,ew,gw⟩ := hq a da
  exact confirm (eqCell ev ew) (equalityClaim gv gw)

theorem termLt (l : TermOK x d) (r : TermOK y d) : MatrixOK (node 7 x y) d := by
  obtain ⟨p,pr,hp⟩ := l _ _ (leftFresh (le_refl _))
  obtain ⟨q,qr,hq⟩ := r _ _ (rightFresh (le_refl _))
  refine ⟨_,Rows.memRow pr qr,?_⟩
  intro a da
  obtain ⟨v,ev,gv⟩ := hp a da
  obtain ⟨w,ew,gw⟩ := hq a da
  exact confirm (ltCell ev ew) (membershipClaim gv gw)

theorem matrixBot (d : M) : MatrixOK (node 10 (num 0) (num 0)) d := by
  refine ⟨_,Rows.botRow d,?_⟩
  intro a _
  apply confirm (bot a)
  refine ⟨num 0,fun b _ e _ r => ⟨False.elim,fun _ => ?_⟩⟩
  apply Free.Intro.deny
  apply (r.down (Choice.negSmall _)).all
  intro _ _ t m _
  exact (Response.eq m.1.1 m.1.1).1 rfl

theorem MatrixOK.imp (l : MatrixOK x d) (r : MatrixOK y d) :
    MatrixOK (node 8 x y) d := by
  obtain ⟨p,pr,hp⟩ := l
  obtain ⟨q,qr,hq⟩ := r
  refine ⟨_,Rows.impRow pr qr,?_⟩
  intro a da
  obtain ⟨cl,gl⟩ := hp a da
  obtain ⟨cr,gr⟩ := hq a da
  apply confirm (impCell (available cl) (available cr))
  apply (Large.both gl gr).map
  rintro b ⟨left,right⟩ e input room
  exact (left e input (room.down (Choice.leftSmall ..))).imp
    (right e input (room.down (Choice.rightSmall ..)))

theorem MatrixOK.both (l : MatrixOK x d) (r : MatrixOK y d) :
    MatrixOK (node 9 x y) d := by
  obtain ⟨p,pr,hp⟩ := l
  obtain ⟨q,qr,hq⟩ := r
  refine ⟨_,Rows.bothRow pr qr,?_⟩
  intro a da
  obtain ⟨cl,gl⟩ := hp a da
  obtain ⟨cr,gr⟩ := hq a da
  apply confirm (conjCell (available cl) (available cr))
  apply (Large.both gl gr).map
  rintro b ⟨left,right⟩ e input room
  exact (left e input (room.down (conjLeft_lt ..))).both
    (fun _ => right e input (room.down (conjRight_lt ..)))

private theorem prepare (l : Graph d a p (high (S d)) v)
    (r : ∀ i, Claim (S d) (pair i a) q (Holds y (pair i a))) :
    Large (fun b => (lt (num 5) b ∧ lt (History.beta v) b) ∧
      GraphAt d a p (high (S d)) v b ∧
      ∀ i, lt i v → ClaimAt (S d) (pair i a) q (Holds y (pair i a)) b) :=
  ((Large.bound _).both (Large.bound _)).both
    (Large.both l (collect v _ (claimDef a d q y) r))

theorem matrixAll (l : TermOK x d) (r : MatrixOK y (S d)) :
    MatrixOK (node 11 x y) d := by
  obtain ⟨p,pr,hp⟩ := l _ _ (rightFresh (le_refl _))
  obtain ⟨q,qr,hq⟩ := r
  refine ⟨_,Rows.allRow pr qr,?_⟩
  intro a da
  obtain ⟨v,ev,g⟩ := hp a da
  have children := fun i => hq _ (drops_next i da)
  apply confirm (allCell ev fun i => available (children i).1)
  apply (prepare g fun i => (children i).2).map
  rintro b ⟨⟨sm,pay⟩,left,right⟩ e input room
  apply room.sub (le_of_lt (lt_succ_self _)) input left (le_of_lt pay)
  intro t m it rt
  exact rt.forallBound it (le_of_lt sm) (le_of_lt pay) m.1.1 right

theorem matrixEx (l : TermOK x d) (r : MatrixOK y (S d)) :
    MatrixOK (node 12 x y) d := by
  obtain ⟨p,pr,hp⟩ := l _ _ (rightFresh (le_refl _))
  obtain ⟨q,qr,hq⟩ := r
  refine ⟨_,Rows.exRow pr qr,?_⟩
  intro a da
  obtain ⟨v,ev,g⟩ := hp a da
  have children := fun i => hq _ (drops_next i da)
  apply confirm (exCell ev fun i => available (children i).1)
  apply (prepare g fun i => (children i).2).map
  rintro b ⟨⟨sm,pay⟩,left,right⟩ e input room
  apply room.sub (le_of_lt (lt_succ_self _)) input left (le_of_lt pay)
  intro t m it rt
  exact rt.existsBound it (le_of_lt sm) (le_of_lt pay) m.1.1 right

theorem rules (K : Kernels M) : Grammar.Rules (TermOK (M := M)) MatrixOK where
  zero := termZero
  var := termVariable
  succ := fun _ _ => TermOK.succ
  add := fun _ _ _ => TermOK.plus K
  mul := fun _ _ _ => TermOK.times K
  pow := fun _ _ _ => TermOK.power K
  bot := matrixBot
  eq := fun _ _ _ => termEq
  ltF := fun _ _ _ => termLt
  imp := fun _ _ _ => MatrixOK.imp
  conj := fun _ _ _ => MatrixOK.both
  all := fun _ _ _ => matrixAll
  ex := fun _ _ _ => matrixEx

theorem matrix (K : Kernels M) (h : Formed (pair d x) (num 0)) : MatrixOK x d := by
  obtain ⟨j,y,eq,ok⟩ := Grammar.formed_induction h termDef matrixDef (rules K)
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  rw [zero_add] at ok
  exact ok

#print axioms matrixAll
#print axioms matrixEx
#print axioms matrix
end LTF.TOP3.Signs
