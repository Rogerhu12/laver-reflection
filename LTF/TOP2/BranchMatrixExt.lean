import LTF.TOP3.MatrixRefl
import LTF.TOP3.RelativeCompare
import LTF.TOP3.NameSeparation

/-!
# Four steps for the literal extensionality line on the dynamic matrix

The first guard bounds the membership tests used by an equality.
Read the lowest such test at the start of the original interval.
Its denial gives a distinguishing member on one compressed image.
The full stack advances to the endpoint of the four-step interval,
whose lower bound is strictly greater. Both resulting membership
signs refer to this same stack and to one installed assignment.
-/
namespace LTF.TOP3.Command.Relative.Scale
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Age
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b K : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw} {A : Look P raw}
  (J : Scale L R A (S K)) {w v : Dial K}

def Difference (J : Scale L R A (S K)) (v : Dial K) (F : M → M) (x y : M) :=
  ∃ z, P.ok (F (num 0)) z ∧ (J.belongs.read v.base).holds (z,x) F ∧
    (J.belongs.excluded v).holds (z,y) F

theorem differenceAt (e : Trace L n C F)
    (a : P.ok (F (num 0)) x) (b : P.ok (F (num 0)) y)
    (gap : J.Apart v.bound F x y) : J.Difference v F x y := by
  obtain ⟨z,m,no⟩ := gap
  have p := R.member a m
  refine ⟨z,p,J.hit (under v.base) (e.ends (J.low (under v.base))) a m,?_⟩
  intro r _ ready j row limit hit
  have u : le v.bound r.val := (roomBottom r).mp ready
  have q := under r
  have high := J.forbid q
  have moved := (e.stop.cut high).map limit
  have seen := ((e.ends high).map row limit).cut high (le_of_lt (lt_succ_self _))
  apply no j row (moved.bound (incLe (spanLe u)))
  exact J.restrictMem q u seen
    (P.valid p row (moved.bound (zero_le _))) (P.valid b row (moved.bound (zero_le _))) hit

end LTF.TOP3.Command.Relative.Scale

/-!
# The observation clock inside the actual stack

A full stack may advance by a nonstandard amount at the first
guard. Only strict growth of its lower endpoint is needed.
All projected ages here come from the given live states.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n m i j k x y K : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {w z : StateAt L P K j} {a b : Dial K}

def Face (w : StateAt L P K j) (a : Dial K) :=
  Link (S (num 0)) j w.2.val (pair a.base.val a.bound)

theorem face (w : StateAt L P K j) (low : le (S (num 0)) j) :
    ∃ a, Face w a := by
  obtain ⟨u,e⟩ := Stack.link low w.2.property
  have active := e.live w.2.property
  obtain ⟨v,g,_,rfl,r,q,t⟩ := Stack.liveStep.mp active
  let v' : Counter K := ⟨v,Stack.liveZero.mp r⟩
  have l : le g v := by rw [Stack.walkZero.mp t]; exact le_add_right ..
  exact ⟨⟨v',g,(roomBottom v').mpr l⟩,e⟩

theorem Face.index (e : Face w a) : Index w a.base.val := lowerLink (i := num 0) (a := a.base.val) (g := a.bound) e

theorem firstTest (a : Dial K) (k : M) :
    Gate K (num 0) (pair a.base.val a.bound) k ↔ le k a.base.val ∧ le a.bound k := by
  rw [gatePair]
  constructor
  · rintro ⟨_,q,t,_,e⟩
    exact ⟨Stack.pushZero.mp q,by rw [Stack.walkZero.mp e]; exact le_add_right ..⟩
  rintro ⟨q,l⟩
  let c : Counter K := ⟨k,le_trans q a.base.property⟩
  obtain ⟨u,t⟩ := (roomBottom c).mpr l
  exact ⟨Stack.liveZero.mpr c.property,Stack.pushZero.mpr q,
    u.val,Stack.liveZero.mpr u.property,Stack.walkZero.mpr t⟩

private theorem projectFirst {u v a b : M}
    (f : Live K j u) (g : Live K j v)
    (r : Link (S (num 0)) j u a) (q : Link (S (num 0)) j v b)
    (walk : Walk j (S n) u v) : ∃ k, Walk (S (num 0)) (S k) a b := by
  obtain ⟨t,rfl,d⟩ := q
  obtain ⟨m,e,p⟩ := r
  have eq : t = m := add_left_cancel e
  subst m
  obtain ⟨k,h,_⟩ := Stack.projects K (S (num 0)) t u v a b n f g p d walk
  exact ⟨k,h⟩

theorem Face.grows (r : Face w a) (q : Face z b)
    (e : (Space L P K j).Step (S n) w z) : lt a.bound b.bound := by
  unfold Face at r q
  obtain ⟨k,h⟩ := projectFirst w.2.property z.2.property r q (n := n) e.2
  have eq := (Stack.walkStep.mp h).1
  rw [eq,clockSucc]
  exact lt_succ.mpr (le_trans (le_add_right a.bound (ticks k a.bound)) (le_add_right _ _))

#print axioms firstTest
#print axioms Face.grows
end LTF.TOP3.Command.Age.Matrix

/-!
# Moving between stack signs and the observation clock

For a negative equality read the least challenge in the original
first guard. In the opposite direction a negative membership test
has to answer every challenge, before returning through the same
row of the table.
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
  {w z : StateAt L (slots p d) K j} {b : Dial K}

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d m) K (spanSize (S K)) B v d)
include book g

theorem Book.atFloor {D : M → M}
    (l : lt (equal x y) d) (f : Face w b)
    (r : At d m w.1.arg x a) (t : At d m w.1.arg y c)
    (no : Negative B v (equal x y) w) (step : Trace L (S n) w.1.col D) :
    (J.level (S b.bound)).deny.holds (a,c) D := by
  have target := (firstTest b b.bound).mpr ⟨bound_le b,le_refl _⟩
  have q := le_trans (bound_le b) b.base.property
  have good : Env.Good P d m (w.1.col (num 0)) w.1.arg := w.1.valid
  exact narrowNo (Q := J.level (S b.bound)) (spanLe (Scale.incLe q)) J.high step
    (good.ok r) (good.ok t) (negativeGate (w := w) g l (notNode (by decide : 0 < 2) _ _)
      J.high f target (book.eqRep p q d x y) r t no)

theorem Book.fromExcluded
    (l : lt (LTF.H.pack 1 [x,y]) d) (f : Face w b)
    (r : At d m w.1.arg x a) (t : At d m w.1.arg y c)
    (no : (J.belongs.excluded b).holds (a,c) w.1.col) :
    Negative B v (LTF.H.pack 1 [x,y]) w := by
  have leaf := notNode (M := M) (by decide : 1 < 2) x y
  apply (g.atomic w l (leafWide J.high leaf) leaf).2.mpr
  obtain ⟨j,row,col⟩ := w.1.src
  refine ⟨_,f,j,row,col,?_⟩
  intro k test
  rw [add_zero]
  obtain ⟨small,large⟩ := (firstTest b k).mp test
  have bound := le_trans small b.base.property
  have start := le_trans bound (le_of_lt (lt_succ_self _))
  let q := spanLe start
  have high := succ_le_of_lt J.high
  apply (((book.memRep p bound d x y).deny high).test high w.1 row col).mpr
  apply (queryNo (p := p) (Q := (J.mem k).weaken q) (w.1.front.cut high) w.1.valid r t).mpr
  intro i act lim hit
  let u : Counter K := ⟨k,bound⟩
  exact no u small ((roomBottom u).mpr large) i act
    (((w.1.front.cut high).map lim).bound (Scale.incLe q)) hit

#print axioms Book.atFloor
#print axioms Book.fromExcluded
end LTF.TOP3.Command.Age.Matrix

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
  {w z : StateAt L (slots p d) K (S (peak d))} {b : Dial K}
open Names (holds sameness)

private theorem iffAgainst {e : Edit P} {R : M} {atom : M → M → M → Prop}
    (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
    (w : StateAt L P K (S (peak d))) (l : lt (iffC x y) d)
    (t : Positive B v x w ∧ Negative B v y w ∨
      Positive B v y w ∧ Negative B v x w) :
    Negative B v (iffC x y) w := by
  have f := conjLow l
  have r := insideNeg l
  apply (g.flipped w l (wideOf hi l)).2.mpr
  apply (g.indicated hi w r).1.mpr
  rcases t with h|h
  · exact .inl ((g.indicated hi w f.1).2.mpr h)
  have m := argR r
  exact .inr ((g.flipped w m (wideOf hi m)).1.mpr ((g.indicated hi w f.2).2.mpr h))

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d m) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

private theorem mismatch (l : lt (sameness x y i) d) (f : Face w b)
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
  let next : StateAt L (slots p d) K (S (peak d)) := (point,w.2)
  have old := (off _ ne _).mp r
  have other := (off _ ne' _).mp t
  refine (g.instanceAt w l (wideOf hi l)).mpr ⟨next,⟨⟨rfl,rfl,off⟩,rfl⟩,?_⟩
  apply iffAgainst g hi next u
  have fn : Face next b := f
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact .inl ⟨(book.memHere (w := next) g low.1 fn.index hz old).mpr h,
      book.fromExcluded (w := next) g low.2 fn hz other k⟩
  exact .inr ⟨(book.memHere (w := next) g low.2 fn.index hz other).mpr h,
    book.fromExcluded (w := next) g low.1 fn hz old k⟩

private theorem disagreeAt (l : lt (sameness x y i) d) (e : lt (equal x y) d)
    (ne : x ≠ i) (ne' : y ≠ i)
    (path : (Space L (slots p d) K (S (peak d))).Step (num 4) w z)
    (yes : Positive B v (sameness x y i) w)
    (no : Negative B v (equal x y) w) : False := by
  have good : Env.Good P d m (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨a,r⟩ := good.get (namesLow e).1
  obtain ⟨c,t⟩ := good.get (namesLow e).2
  have start := good.ok r
  have other := good.ok t
  have enough : le (S (num 0)) (S (peak d)) := Scale.incLe (zero_le _)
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
  let o : StateAt L (slots p d) K (S (peak d)) := (y',z.2)
  have large : le (add (spanSize (S K)) (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have up : Further (spanSize (S K)) w o := by
    refine ⟨(Stack.ordered K (S (peak d))).walk (x := w.2) (y := z.2)
      (n := S (S (S (S (num 0))))) path.2,?_⟩
    intro Q p
    change Q.holds y'.arg y'.col
    rw [arg,col]
    exact pre.carry Q large here
      (Q.move (w.1.front.cut large) w.1.valid row (pre.start.bound large) p)
  have holds := up.carry large (g _ l).1.1 (Rank.fits l).1 yes
  apply g.noBoth hi (book.leaves p d) o l holds
  have read {i a} (t : At d m w.1.arg i a) :
      At d m o.1.arg i (P.push j a) := by
    change At d m y'.arg i (P.push j a)
    rw [arg]
    exact Env.moved p good row (pre.start.bound (zero_le _)) t
  apply mismatch (w := o) book g hi l (show Face o b from q) ne ne' (read r) (read t)
  change J.Difference b y'.col _ _ ∨ J.Difference b y'.col _ _
  rw [col]
  have a' := pre.keep (pre.okAt start row)
  have c' := pre.keep (pre.okAt other row)
  exact Or.imp (J.differenceAt pre a' c') (J.differenceAt pre c' a') gap

theorem extAt (l : lt (Names.extCode x y i) d) (ne : x ≠ i) (ne' : y ≠ i) :
    RateCost L p K (S (peak d)) d B v (num 4) (Names.extCode x y i) := by
  have large : le (add (spanSize (S K)) (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have h := subLow l
  have q := subLow h
  apply generalizeAt g large l (Rank.fits l)
  apply generalizeAt g large h (Rank.fits h)
  refine ⟨q,?_⟩
  intro w z path no
  obtain ⟨yes,bad⟩ := (g.indicated hi w q).2.mp no
  exact disagreeAt (w := w) (z := z) book g hi (argL q) (argR q) ne ne' path yes bad

private theorem extRateAt {q : M} (code : q = Names.extCode (num 0) (num 1) (num 2))
    (l : lt q d) : RateCost L p K (S (peak d)) d B v (num 4) q := by
  rw [code] at l ⊢
  exact extAt book g hi l (fun h => (show (0 : Nat) ≠ 2 by decide) (num_inj.mp h))
    (fun h => (show (1 : Nat) ≠ 2 by decide) (num_inj.mp h))

theorem extRate (l : lt (num LTF.B.ZAx.ext.form.code) d) :
    RateCost L p K (S (peak d)) d B v (num 4) (num LTF.B.ZAx.ext.form.code) :=
  extRateAt book g hi (q := num LTF.B.ZAx.ext.form.code) H6.Free.extLabel l

#print axioms extRate
end LTF.TOP3.Command.Age.Matrix