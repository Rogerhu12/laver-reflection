import LTF.TOP2.BranchEmpty
import LTF.TOP3.RelativeNumerals
import LTF.TOP3.LookExpiry

/-!
# Representatives of arbitrary internal numerals in a live matrix

The comparison is read at the zeroth index of the actual stack.
After transport, projection of the same stack permits restriction
of the original comparison to the new index.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri slots finite atOld atFixed installOld oldPresent)
open Relative (Look Scale Trace spanSize)
open Names (holds beta omega succTest nextPoint closure basePoint inductiveSet)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n m v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w u o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}

def Digit (J : Scale c.series R A (S K))
    (w : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))) (i n : M) :=
  Names.Ok s (w.1.col (num 0)) (beta n) ∧
    ∃ x, At d b w.1.arg i x ∧
      ∀ m, Index w m → (J.level m).holds (x,beta n) w.1.col

theorem Digit.edit (a : Digit J w i n)
    (alt : Update (Env.edit (finite g p) d) j w u) (ne : i ≠ j) :
    Digit J u i n := by
  obtain ⟨old,x,t,r⟩ := a
  refine ⟨?_,x,(alt.1.2.2 i ne x).mp t,?_⟩
  · rw [← alt.1.2.1]
    exact old
  intro q h
  unfold Index at h
  rw [← alt.2] at h
  rw [← alt.1.2.1]
  exact r q h

theorem Digit.later (a : Digit J w i n)
    (e : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S m) w u) :
    Digit J u i n := by
  obtain ⟨old,x,t,r⟩ := a
  have tr := Trace.ofStep e.1
  have mono := le_of_lt (tr.forward.before (zero_le _) (zero_le _))
  have ok := Env.Good.ok w.1.valid t
  have known := oldPresent g p old
  refine ⟨⟨u.1.front.bound (zero_le _),old.2.mono mono mono⟩,x,?_,?_⟩
  · rw [e.1.2.1]
    exact t
  intro k link
  obtain ⟨q,orig⟩ := Stack.link (zero_le _) w.2.property
  have push := (Stack.ordered K (S (peak d))).walk (x := w.2) (y := u.2) (n := S m) e.2
  have leq := Stack.pushZero.mp (orig.push link w.2.property u.2.property push)
  have qk := le_trans (indexBound (w := w) orig) (le_of_lt (lt_succ_self _))
  exact J.restrict qk leq (tr.ends (J.low qk)) (tr.keep ok) (tr.keep known)
    (tr.retain (A := J.level q) (J.low qk) ok known (r q orig))

theorem Digit.move (a : Digit J w i n) (pos : lt (num 0) h)
    (e : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Move w u) :
    Digit J u i n := by
  obtain ⟨old,x,t,r⟩ := a
  obtain ⟨j,row,col,arg⟩ := e.1
  have size {k} (hk : le k H) : lt (T.action j (w.1.col k)) s := by
    change lt (image T j w.1.col k) s
    rw [← col]
    exact u.1.front.bound hk
  have sm := size (zero_le _)
  have mono := T.act_ge (le_of_lt old.1) j
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have known := oldPresent g p old
  have fixed : (slots g p).push j (beta n) = beta n :=
    (g.base.step old row sm).trans (Names.betaPush pos (lt_of_le_of_lt w.1.front.start old.1) row n)
  refine ⟨?_,(slots g p).push j x,?_,?_⟩
  · rw [col]
    exact ⟨sm,old.2.mono mono mono⟩
  · rw [arg]
    exact Env.moved (finite g p) good row sm t
  intro k link
  obtain ⟨q,orig⟩ := Stack.link (zero_le _) w.2.property
  have leq := Stack.pushZero.mp (orig.push link w.2.property u.2.property e.2)
  have qk := le_trans (indexBound (w := w) orig) (le_of_lt (lt_succ_self _))
  have seen := sight (w := u) (J.low qk)
  rw [col] at seen ⊢
  have shifted : (J.level q).holds ((slots g p).push j x,(slots g p).push j (beta n))
      (image T j w.1.col) :=
    (J.level q).move (x := (x,beta n)) (w.1.front.cut (J.low qk)) ⟨good.ok t,known⟩
      row (size (J.low qk)) (r q orig)
  have alive := (slots g p).valid known row sm
  rw [fixed] at shifted alive
  exact J.restrict qk leq seen ((slots g p).valid (good.ok t) row sm) alive shifted

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f

theorem Book.digitAt (lo : lt (holds j i) d) (old : atOld w.1 i (omega M))
    (yes : Positive B v (holds j i) w) : ∃ n, Digit J w j n := by
  obtain ⟨x,t⟩ := Env.Good.get w.1.valid (Names.lhs (j := 1) i lo)
  obtain ⟨q,orig⟩ := Stack.link (zero_le _) w.2.property
  have hit := (bk.memHere (w := w) f lo orig t old.1).mp yes
  obtain ⟨n,good,eq⟩ := (J.atOmega (Heredity.Expiry.restrictedOrigin g p) old.2).mp hit
  refine ⟨n,good,x,t,?_⟩
  intro k link
  rw [link.unique w.2.property orig]
  exact eq

theorem Book.betaInside (lo : lt (holds j i) d) (old : atOld w.1 i (omega M))
    (a : atOld w.1 j (beta n)) : Positive B v (holds j i) w := by
  obtain ⟨q,orig⟩ := Stack.link (zero_le _) w.2.property
  have qk := le_trans (indexBound (w := w) orig) (le_of_lt (lt_succ_self _))
  apply (bk.memHere (w := w) f lo orig a.1 old.1).mpr
  exact J.hit qk (sight (w := w) (J.low qk)) (oldPresent g p old.2)
    ((g.base.entry old.2 _).mpr ⟨a.2,Names.memOmega.mpr ⟨n,rfl⟩⟩)

#print axioms Digit.edit
#print axioms Digit.later
#print axioms Digit.move
#print axioms Book.digitAt
#print axioms Book.betaInside
end LTF.TOP3.Command.Age.Matrix
