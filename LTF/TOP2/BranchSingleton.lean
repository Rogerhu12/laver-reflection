import LTF.TOP2.BranchBlockRead
import LTF.TOP2.BranchIntersects
import LTF.TOP2.BranchInfinity

/-!
# The raw singleton has no minimal element for the dynamic signs

The sole old member is ω + (K + 1), with K the actual upper bound
on the zeroth stack index. The two steps pay for the universal
rejection and for decreasing this index on a moved assignment.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri slots finite atOld installOld oldPresent restrictedOrigin)
open Relative (Look Scale Trace spanSize)
open Names (holds Ok Fits Pairing)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n m v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w u o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}

structure Single (w : StateAt c.series (Env.slots (finite g p) d) K (S (peak d)))
    (i y : M) : Prop where
  arg : atOld w.1 i y
  fit : Names.Fits (w.1.col (num 0)) (S K)
  pair : Pairing (Relative.Block.term (S K)) (Relative.Block.term (S K)) y

theorem Single.edit (a : Single w i y)
    (e : Update (Env.edit (finite g p) d) j w u) (ij : i ≠ j) :
    Single u i y :=
  ⟨a.arg.edit e.1 ij,by rw [← e.1.2.1]; exact a.fit,a.pair⟩

theorem Single.later (a : Single w i y)
    (e : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S n) w u) :
    Single u i y :=
  ⟨a.arg.later e.1,a.fit.mono
    (le_of_lt ((Trace.ofStep e.1).forward.before (zero_le _) (zero_le _))),a.pair⟩

theorem Single.move (pos : lt (num 1) h) (a : Single w i y)
    (e : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Move w u) :
    ∃ y', Single u i y' := by
  obtain ⟨j,row,col,arg⟩ := e.1
  have sm : lt (T.action j (w.1.col (num 0))) s := by
    change lt (image T j w.1.col (num 0)) s
    rw [← col]
    exact u.1.front.bound (zero_le _)
  have x₀ := Relative.Block.visible pos w.1.front a.fit
  have y₀ := a.arg.2
  have fix := Relative.Block.fixed g.base pos w.1.front a.fit row sm
  rw [g.base.step x₀ row sm] at fix
  have pair := a.pair.moves (lt_trans zero_lt_one pos) x₀ x₀ y₀ row sm
  rw [fix] at pair
  refine ⟨_,⟨?_,?_,?_⟩,?_,pair⟩
  · rw [arg]
    have mv := Env.moved (finite g p) w.1.valid row sm a.arg.1
    change At _ _ _ _ (P.push j y) at mv
    rwa [g.base.step y₀ row sm] at mv
  · rw [col]
    exact sm
  · rw [col]
    exact (Names.action (lt_trans zero_lt_one pos) y₀ row sm).2.2
  rw [col]
  exact a.fit.mono (T.act_ge (le_of_lt y₀.1) j)

theorem Single.only (pos : lt (num 1) h) (a : Single w i y) (z : M) :
    raw (w.1.col (num 0)) z y ↔ z = Relative.Block.term (S K) := by
  rw [g.base.entry a.arg.2]
  constructor
  · intro e
    exact Or.elim ((a.pair z).mp e.2) id id
  rintro rfl
  exact ⟨Relative.Block.visible pos w.1.front a.fit,(a.pair _).mpr (.inl rfl)⟩

def minimalAt (i j k : M) := conj (holds j i) (disjointAt i j k)

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f hi

private theorem notMinimal (pos : lt (num 1) h) (lo : lt (minimalAt i j k) d)
    (ik : i ≠ k) (jk : j ≠ k) (a : Single w i y)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S n) w o)
    (yes : Positive B v (minimalAt i j k) w) : False := by
  have inner := insideNeg lo
  obtain ⟨yes₁,no⟩ := (f.indicated hi w inner).2.mp ((f.flipped w lo (wideOf hi lo)).1.mp yes)
  have yes₂ := (f.flipped w (argR inner) (wideOf hi (argR inner))).2.mp no
  obtain ⟨m,idx⟩ := Stack.link (zero_le _) w.2.property
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have small : lt j d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (argL inner)
  obtain ⟨z,t⟩ := good.get small
  obtain ⟨x,member,eq⟩ := (bk.memHere (w := w) f (argL inner) idx t a.arg.1).mp yes₁
  obtain rfl := (a.only pos x).mp member
  have code : J.Readable := by
    refine ⟨U,bk.dp,?_⟩
    intro n i j x y low ax ay
    exact bk.read n low ax ay
  have low := le_of_lt (lt_succ_self K)
  have self := Relative.Block.loop (restrictedOrigin g p) pos (finite g p) code low
    (sight (w := w) (J.low low)) a.fit (lt_succ_self K)
  exact bk.overlap f hi (conjLow lo).2 ik jk a.arg.1 t member self idx eq path yes₂

theorem Book.noneAfter (pos : lt (num 1) h) (lo : lt (existsC j (minimalAt i j k)) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : Single w i y)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 2) w o) :
    Negative B v (existsC j (minimalAt i j k)) o := by
  rw [numeral 1,numeral 0] at path
  apply (f.flipped o lo (wideOf hi lo)).2.mpr
  apply f.allAfter hi (insideNeg lo) path
  intro x z q move step edit no
  obtain ⟨y',box⟩ := a.move pos move
  obtain ⟨t,left,_⟩ := edit.lift step
  have inner := subLow (insideNeg lo)
  exact notMinimal (w := z) (o := t) bk f hi pos (exLow lo).2 ik jk (box.edit edit ij)
    left ((f.flipped z inner (wideOf hi inner)).2.mp no)

#print axioms Single.move
#print axioms Book.noneAfter
end LTF.TOP3.Command.Age.Matrix
