import LTF.SUPPLY.TranslateTerms
import LTF.H6.FreeIntro

/-!
# Local matrix rules for the positive internal reading

Equality, membership, conjunction, falsity and bounded existence have
unconditional local soundness. The universal rule displays its precise
remaining input: introduction of the compiler's localized natural test.
None of these statements is restricted to external arithmetic syntax.
-/
namespace LTF.SUPPLY.TranslateMatrix
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Binders (Pos)
open LTF.H6.Assignment (Admissible Change)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Tower (names)
open LTF.I.Translate.Internal LTF.I.Translate.Source
open LTF.SUPPLY.TranslatePositive LTF.SUPPLY.TranslateTerms

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e u x y p q v : M}

def Claim (d a p : M) (P : Prop) :=
  ∀ e, Input a d e → Admissible (names (num 0)) e → Pos p e → P

def Matrix (c d p : M) :=
  ∀ a, Drops a d (num 0) →
    Cell c a (Holds c a) ∧ Claim d a p (Holds c a)

theorem appendInput (h : Input a d e) (i : M)
    (change : Change e (high d) (beta i) u) :
    Input (pair i a) (S d) u := by
  refine ⟨drops_next i h.1,?_⟩
  intro j l depth z entry
  rcases zero_or_succ j with rfl|⟨j,rfl⟩
  · rw [zero_add] at depth
    obtain rfl := succ_inj depth
    rw [gets_unique entry (gets_first i a)]
    exact change.1
  · rw [succ_add] at depth
    have oldDepth := succ_inj depth
    have ne : high l ≠ high d := by
      intro same
      have ld : lt l d := by
        rw [oldDepth]
        exact lt_of_lt_of_le (lt_succ_self l) (le_add_left j (S l))
      have eq := add_right_cancel same
      rw [eq] at ld
      exact lt_irrefl _ ld
    obtain ⟨tail,_,drop⟩ := entry
    have step := drops_cons_iff.mp drop
    exact change.2 _ ne _ (h.2 j l oldDepth z
      ⟨tail,lt_of_lt_of_le (snd_lt_pair z tail) (lt_succ.mp step.2.1),step⟩)

private theorem adjacentNe (d : M) : high (S d) ≠ high d := by
  intro eq
  have same : S d = d := add_right_cancel eq
  have bad := lt_succ_self d
  rw [same] at bad
  exact lt_irrefl _ bad

theorem existsPositive {P : M → Prop}
    (bound : TranslatePositive.Graph d a p (high (S d)) v)
    (body : ∀ i, Claim (S d) (pair i a) q (P i))
    (input : Input a d e) (adm : Admissible (names (num 0)) e)
    (yes : Pos (exAt d p q) e) : ∃ i, lt i v ∧ P i := by
  obtain ⟨x,dx,u,nu,pu⟩ := Free.openEx yes
  obtain ⟨pp,rest⟩ := Free.splitConj pu
  have iu := input.fresh (le_of_lt (lt_succ_self d)) nu.1
  have du := Assignment.preserves adm dx nu.1
  have ex := bound u iu du x nu.1.1 pp
  obtain ⟨y,dy,w,nw,pw⟩ := Free.openEx rest
  obtain ⟨guard,child⟩ := Free.splitConj pw
  obtain ⟨nat,mem⟩ := Free.splitConj guard
  have dw := Assignment.preserves du dy nw.1
  obtain ⟨i,ey⟩ := Binders.numeralOf (Binders.readNumber dw nat nw.1.1)
  have highX := nw.1.2 _ (adjacentNe d) x nu.1.1
  have member := Free.readMem mem nw.1.1 highX
  rw [ey,ex] at member
  have small : lt i v :=
    ((Names.comparable.mp member).resolve_left (lt_irrefl _)).2
  have iw : Input (pair i a) (S d) w := appendInput iu i (ey ▸ nw.1)
  exact ⟨i,small,body i w iw dw child⟩

def NaturalPositive (d : M) :=
  ∀ e i, Admissible (names (num 0)) e → Lookup e (high d) (beta i) →
    Pos (natural (high d)) e

theorem forallPositive {P : M → Prop} (numbers : NaturalPositive d)
    (bound : TranslatePositive.Graph d a p (high (S d)) v)
    (body : ∀ i, Claim (S d) (pair i a) q (P i))
    (input : Input a d e) (adm : Admissible (names (num 0)) e)
    (yes : Pos (allAt d p q) e) : ∀ i, lt i v → P i := by
  obtain ⟨x,dx,u,nu,pu⟩ := Free.openEx yes
  obtain ⟨pp,all⟩ := Free.splitConj pu
  have iu := input.fresh (le_of_lt (lt_succ_self d)) nu.1
  have du := Assignment.preserves adm dx nu.1
  have ex := bound u iu du x nu.1.1 pp
  intro i hi
  obtain ⟨w,nw⟩ := Choice.nextExists u (high d) (beta i)
  have di : names (num 0) (beta i) := Names.finite_dom _ _
  have dw := Assignment.preserves du di nw.1
  have iw := appendInput iu i nw.1
  have imp := Free.positiveInstance all di nw
  have highX := nw.1.2 _ (adjacentNe d) x nu.1.1
  have member : Names.mem (beta i) x := by
    rw [ex]
    exact Names.comparable.mpr (.inr ⟨rfl,hi⟩)
  have guard : Pos (guardAt d) w := Free.Intro.both
    (numbers w i dw nw.1.1) ((Free.membership nw.1.1 highX).1.mpr member)
  exact body i w iw dw (Free.mpAt guard imp)

theorem botPositive (e : M) : ¬ Pos (botCode M) e := by
  intro yes
  obtain ⟨x,_,_,u,nu,no⟩ := Free.selectorCounter (Free.negativeOfNeg yes)
  exact (Free.equality nu.1.1 nu.1.1).2.mp no rfl

private theorem leftFresh (d : M) : Fresh d (S (S d)) (high d) :=
  ⟨d,rfl,le_refl _,lt_trans (lt_succ_self d) (lt_succ_self _)⟩

private theorem rightFresh (d : M) : Fresh d (S (S d)) (high (S d)) :=
  ⟨S d,rfl,le_of_lt (lt_succ_self d),lt_succ_self _⟩

theorem equalityRule
    (l : TermSound a d (S (S d)) (high d) p)
    (r : TermSound b d (S (S d)) (high (S d)) q) :
    Matrix (node 6 a b) d (relationAt 0 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (leftFresh d)
  obtain ⟨w,hw,h⟩ := r e he (rightFresh d)
  have cell := eqCell hv hw
  exact ⟨cell.canonical,fun u input adm yes =>
    cell.truth.mpr (equalityPositive g h input adm yes)⟩

theorem membershipRule
    (l : TermSound a d (S (S d)) (high d) p)
    (r : TermSound b d (S (S d)) (high (S d)) q) :
    Matrix (node 7 a b) d (relationAt 1 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (leftFresh d)
  obtain ⟨w,hw,h⟩ := r e he (rightFresh d)
  have cell := ltCell hv hw
  exact ⟨cell.canonical,fun u input adm yes =>
    cell.truth.mpr (membershipPositive g h input adm yes)⟩

theorem conjunctionRule (l : Matrix a d p) (r : Matrix b d q) :
    Matrix (node 9 a b) d (conj p q) := by
  intro e he
  obtain ⟨lc,lp⟩ := l e he
  obtain ⟨rc,rp⟩ := r e he
  have cell := conjCell lc rc
  refine ⟨cell.canonical,?_⟩
  intro u input adm yes
  obtain ⟨px,py⟩ := Free.splitConj yes
  exact cell.truth.mpr ⟨lp u input adm px,rp u input adm py⟩

theorem falseRule (d : M) :
    Matrix (node 10 (num 0) (num 0)) d (botCode M) :=
  fun e _ => ⟨(I.Translate.Source.bot e).canonical,fun u _ _ yes => (botPositive u yes).elim⟩

theorem existsRule
    (l : TermSound a d (S (S d)) (high (S d)) p)
    (r : Matrix b (S d) q) : Matrix (node 12 a b) d (exAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (rightFresh d)
  have cell := exCell hv (fun i => (r (pair i e) (drops_next i he)).1)
  refine ⟨cell.canonical,?_⟩
  intro u input adm yes
  exact cell.truth.mpr (existsPositive g
    (fun i => (r (pair i e) (drops_next i he)).2) input adm yes)

theorem forallRule (numbers : NaturalPositive d)
    (l : TermSound a d (S (S d)) (high (S d)) p)
    (r : Matrix b (S d) q) : Matrix (node 11 a b) d (allAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (rightFresh d)
  have cell := allCell hv (fun i => (r (pair i e) (drops_next i he)).1)
  refine ⟨cell.canonical,?_⟩
  intro u input adm yes
  exact cell.truth.mpr (forallPositive numbers g
    (fun i => (r (pair i e) (drops_next i he)).2) input adm yes)

#print axioms existsPositive
#print axioms forallPositive
#print axioms equalityRule
#print axioms membershipRule
#print axioms conjunctionRule
#print axioms falseRule
#print axioms existsRule
#print axioms forallRule
end LTF.SUPPLY.TranslateMatrix
