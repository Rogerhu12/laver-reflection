import LTF.RULES.MatrixFirstDial
import LTF.RULES.MatrixShortSource
import LTF.RULES.MatrixShortImmediate
import LTF.H6.FreeExt
import LTF.TOP3.MatrixTransport

/-!
# An actual changed assignment refuting pointwise agreement

The new slot is installed only after the distinguishing member
has been chosen. Its two membership commands share the assignment,
stack and physical point of the original matrix. The full stack advances through the
original four-step interval. Its endpoint is used on the three-step
physical trace found by the signed comparison.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At slots edit)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r i j k x y m u v d B K a c : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P m} {U : M → M → Prop}
  {w z : StateAt L (slots p d) K (peak d)} {b : Dial K}
open Names (holds sameness)
open LTF.RULES

private theorem iffAgainst {e : Edit P} {R : M} {atom : M → M → M → Prop}
    (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
    (w : StateAt L P K (peak d)) (l : lt (iffC x y) d)
    (two : le (num 2) (peak d))
    (bound : MatrixCheckedRank.CodeBound (peak d) (iffC x y))
    (t : Positive B v x w ∧ Negative B v y w ∨
      Positive B v y w ∧ Negative B v x w) :
    Negative B v (iffC x y) w := by
  have f := conjLow l
  have r := insideNeg l
  apply (g.flipped w l (wideOf hi l)).2.mpr
  apply (MatrixShortImmediate.indicated g hi two w r (insideNeg bound)).1.mpr
  rcases t with h|h
  · exact .inl ((MatrixShortImmediate.indicated g hi two w f.1 (conjLow bound).1).2.mpr h)
  have m := argR r
  exact .inr ((g.flipped w m (wideOf hi m)).1.mpr
    ((MatrixShortImmediate.indicated g hi two w f.2 (conjLow bound).2).2.mpr h))

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d m) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d))
include book g hi two

private theorem mismatch (l : lt (sameness x y i) d) (f : Face w b)
    (bound : MatrixCheckedRank.CodeBound (peak d) (sameness x y i))
    (ne : x ≠ i) (ne' : y ≠ i)
    (r : At d m w.1.arg x a) (t : At d m w.1.arg y c)
    (gap : J.Difference b w.1.col a c ∨ J.Difference b w.1.col c a) :
    Negative B v (sameness x y i) w := by
  have u := subLow l
  have low := iffLow u
  have good : Env.Good P d m (w.1.col (num 0)) w.1.arg := w.1.valid
  have choose : ∃ z, P.ok (w.1.col (num 0)) z ∧
      ((J.belongs.read b.base).holds (z,a) w.1.col ∧
          (J.belongs.excluded b).holds (z,c) w.1.col ∨
       (J.belongs.read b.base).holds (z,c) w.1.col ∧
          (J.belongs.excluded b).holds (z,a) w.1.col) := by
    rcases gap with ⟨z,ok,h⟩|⟨z,ok,h⟩
    · exact ⟨z,ok,.inl h⟩
    exact ⟨z,ok,.inr h⟩
  obtain ⟨z,ok,h⟩ := choose
  obtain ⟨arg,aok,off,hz⟩ := Env.install p good (varLow l) ok
  let point : Point L (slots p d) :=
    ⟨w.1.col,w.1.time,arg,w.1.bound,w.1.src,w.1.front,aok⟩
  let next : StateAt L (slots p d) K (peak d) := (point,w.2)
  have old := (off _ ne _).mp r
  have other := (off _ ne' _).mp t
  refine (g.instanceAt w l (wideOf hi l)).mpr ⟨next,⟨⟨rfl,rfl,off⟩,rfl⟩,?_⟩
  apply iffAgainst g hi next u two (subLow bound)
  have fn : Face next b := f
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact .inl ⟨(book.memHere (w := next) g low.1 fn.index hz old).mpr h,
      book.fromExcluded (w := next) g low.2 fn hz other k⟩
  exact .inr ⟨(book.memHere (w := next) g low.2 fn.index hz other).mpr h,
    book.fromExcluded (w := next) g low.1 fn hz old k⟩

private theorem disagreeAt (l : lt (sameness x y i) d) (e : lt (equal x y) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (sameness x y i))
    (ne : x ≠ i) (ne' : y ≠ i)
    (path : (Space L (slots p d) K (peak d)).Step (num 4) w z)
    (yes : Positive B v (sameness x y i) w)
    (no : Negative B v (equal x y) w) : False := by
  have good : Env.Good P d m (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨a,r⟩ := good.get (namesLow e).1
  obtain ⟨c,t⟩ := good.get (namesLow e).2
  have start := good.ok r
  have other := good.ok t
  have enough : le (S (num 0)) (peak d) := by
    rw [← numeral 0]
    exact le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 2))) two
  obtain ⟨u,f⟩ := face w enough
  obtain ⟨b,q⟩ := face z enough
  rw [numeral 3,numeral 2,numeral 1,numeral 0] at path
  have tr := Trace.ofStep path.1
  have denied := book.atFloor (w := w) g e f r t no tr
  have small := succ_le_of_lt (f.grows q path)
  have h := le_trans (bound_le b) (Scale.under b.base)
  have p₀ := J.forbid (le_trans small h)
  have falseAt : ¬ (J.level (S u.bound)).holds (a,c) z.1.col :=
    fun hit => (J.level (S u.bound)).clash (x := (a,c)) (tr.stop.cut p₀)
      ⟨tr.keep start,tr.keep other⟩ hit denied
  obtain ⟨j,F,row,pre,gap⟩ := J.compare h small tr start other falseAt
  have here := pre.okAt (P := slots p d) w.1.valid row
  obtain ⟨_,y',_,_,col,_,arg⟩ := pre.realize here
  let o : StateAt L (slots p d) K (peak d) := (y',z.2)
  have large : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) _) hi
  have up : Further (spanSize (S K)) w o := by
    refine ⟨(Stack.ordered K (peak d)).walk (x := w.2) (y := z.2)
      (n := S (S (S (S (num 0))))) path.2,?_⟩
    intro Q p
    change Q.holds y'.arg y'.col
    rw [arg,col]
    exact pre.carry Q large here
      (Q.move (w.1.front.cut large) w.1.valid row (pre.start.bound large) p)
  have holds := up.carry large (g _ l).1.1
    (MatrixCheckedRank.fits (lt_of_lt_of_le (zero_lt_succ _) enough) bound).1 yes
  apply MatrixShortImmediate.noBoth g hi two (book.leaves p d) o l bound holds
  have read {i a} (t : At d m w.1.arg i a) :
      At d m o.1.arg i (P.push j a) := by
    change At d m y'.arg i (P.push j a)
    rw [arg]
    exact Env.moved p good row (pre.start.bound (zero_le _)) t
  apply mismatch (w := o) book g hi two l (show Face o b from q) bound ne ne' (read r) (read t)
  change J.Difference b y'.col _ _ ∨ J.Difference b y'.col _ _
  rw [col]
  have a' := pre.keep (pre.okAt start row)
  have c' := pre.keep (pre.okAt other row)
  exact Or.imp (J.differenceAt pre a' c') (J.differenceAt pre c' a') gap

theorem shortExtAt (l : lt (Names.extCode x y i) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (Names.extCode x y i))
    (ne : x ≠ i) (ne' : y ≠ i) :
    RateCost L p K (peak d) d B v (num 4) (Names.extCode x y i) := by
  have large : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) _) hi
  have pos := lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two
  have h := subLow l
  have q := subLow h
  apply generalizeAt g large l (MatrixCheckedRank.fits pos bound)
  apply generalizeAt g large h (MatrixCheckedRank.fits pos (subLow bound))
  refine ⟨q,?_⟩
  intro w z path no
  have qb := subLow (subLow bound)
  obtain ⟨yes,bad⟩ := (MatrixShortImmediate.indicated g hi two w q qb).2.mp no
  exact disagreeAt (w := w) (z := z) book g hi two (argL q) (argR q)
    (argL qb) ne ne' path yes bad

theorem shortExtRate (l : lt (num LTF.B.ZAx.ext.form.code) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (num LTF.B.ZAx.ext.form.code)) :
    RateCost L p K (peak d) d B v (num 4) (num LTF.B.ZAx.ext.form.code) := by
  have code : (num LTF.B.ZAx.ext.form.code : M) =
      Names.extCode (num 0) (num 1) (num 2) := H6.Free.extLabel
  rw [code] at l bound ⊢
  exact shortExtAt book g hi two l bound (fun h => (show (0 : Nat) ≠ 2 by decide) (num_inj.mp h))
    (fun h => (show (1 : Nat) ≠ 2 by decide) (num_inj.mp h))

open LTF.I.References LTF.B.HeadCheck

theorem shortExtOrigin {q o : M} (hit : Wire.Occurs d q (one 7 o))
    (checked : Checked (singleton q (one 7 o)) q)
    (run : Runs (LTF.B.Raw.ZACode.fixed .ext) (pair o q) (num 1)) :
    RateCost L p K (peak d) d B v (stages d) q := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := MatrixShortSource.occurrenceBound hit checked
  obtain ⟨rfl,rfl⟩ := ZF.literal .ext run
  apply rateWeaken (shortExtRate book g hi two low bound)
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
    (le_trans (widthBase (S (add (peak d) (peak d)))) (widthFits _))

#print axioms shortExtAt
#print axioms shortExtRate
#print axioms shortExtOrigin
end LTF.TOP3.Command.Age.Matrix
