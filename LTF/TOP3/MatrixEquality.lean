import LTF.TOP3.MatrixTransport
import LTF.TOP3.MatrixSource

/-! The equality rule uses one copy of its antecedent. The new
assignment is the rename obtained by executing the original
substitution. Its cost is bounded by the existing profile count. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


theorem Joint.ofRename (book : Book J U)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (l : lt (equal x y) d) (yes : Positive B v (equal x y) w)
    (u : Update (edit p d) x w z) (k : Rename d b x y z.1.arg w.1.arg) :
    Joint J p d j w z := by
  have ok : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨i,e⟩ := Stack.link (zero_le _) w.2.property
  refine ⟨u.1.1,u.1.2.1,u.2,i,e,?_⟩
  intro n r t a b₁
  by_cases h : n = x
  · subst n
    exact (book.eqHere (w := w) g l e a ((k.2 t).mp b₁)).mp yes
  have same := ok.unique a ((k.1 n h t).mp b₁)
  rw [← same]
  have low := Scale.incLe (indexBound (w := w) e)
  exact J.refl low (sight (w := w) (J.low low)) (ok.ok a)

variable {I : Scale C.series E A (S K)}
  (book : Book I U)
  (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

theorem equalityPaid (l : lt (arrow (equal x y) (arrow a u)) d) (f : WF a) :
    ClosesAt I p d B v (stages d) a := by
  have size := (Syntax.smallerArrow (Syntax.smallerArrow
    (lt_trans l (Syntax.peakBound d))).2).1
  apply (layered (C := C) book g hi a u _ size (argR l) f).later
  refine le_trans ?_ (widthFits (add (peak d) (peak d)))
  rw [Syntax.widthNext (S (add (peak d) (peak d)))]
  exact le_add_right ..

theorem equalityRule (l : lt c d) (r : Replacement c) :
    Cost C.series p K (S (peak d)) d B v (stages d) c := by
  obtain ⟨x,y,a,u,rfl,wf,safe,sub⟩ := r
  intro w t path no
  obtain ⟨eq,n⟩ := (g.indicated hi w l).2.mp no
  obtain ⟨yes,bad⟩ := (g.indicated hi w (argR l)).2.mp n
  have h := namesLow (argL l)
  obtain ⟨z,k,rename,neg⟩ := negativeRename (C := C) g hi h.1 h.2
    (argL (argR l)) (argR (argR l)) wf safe sub w bad
  exact equalityPaid (C := C) book g hi l wf w z t
    (Joint.ofRename book g (argL l) eq k rename) path yes neg

open LTF.I.References

theorem logicalPaid (small : lt i (num 7)) (hit : Wire.Occurs d c (pair i u))
    (ok : Checked (singleton c (pair i u)) c) :
    RateCost C.series p K (S (peak d)) d B v (stages d) c := by
  have l := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  refine ⟨l,?_⟩
  intro w t path no
  have r := logicalCases (C := C) w book g hi small hit ok no
  exact equalityRule (C := C) book g hi l r w t path no

#print axioms equalityPaid
#print axioms logicalPaid
end LTF.TOP3.Command.Age.Matrix