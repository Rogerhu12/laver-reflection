import LTF.TOP2.BranchSuccessor

/-!
# The infinity line on one stack in five steps

The first step opens a moved counterexample to closure. At its
edited point the given member denotes an arbitrary internal numeral.
One more physical step admits its successor. The three remaining
steps open the universal body and rule out a failed successor test.
The base case shares the original interval.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h i x y v l H K B d R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {atom : M → M → M → Prop} {e : Edit P}
  {w u : StateAt L P K (S (peak d))}
  (f : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
include f hi

theorem Lines.bothHere (lo : lt (conj x y) d)
    (a : Positive B v x w) (b : Positive B v y w) :
    Positive B v (conj x y) w := by
  have low := insideNeg lo
  exact (f.flipped w lo (wideOf hi lo)).1.mpr ((f.indicated hi w low).2.mpr
    ⟨a,(f.flipped w (argR low) (wideOf hi (argR low))).2.mpr b⟩)

theorem Lines.exHere (lo : lt (existsC i x) d) (edit : Update e i w u)
    (a : Positive B v x u) : Positive B v (existsC i x) w := by
  have low := insideNeg lo
  have sub := subLow low
  exact (f.flipped w lo (wideOf hi lo)).1.mpr
    ((f.instanceAt w low (wideOf hi low)).mpr ⟨u,edit,(f.flipped u sub (wideOf hi sub)).2.mpr a⟩)

end LTF.TOP3.Command.Age.Matrix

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

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f hi

theorem Book.baseAfter (pos : lt (num 0) h) (lo : lt (basePoint i j r) d)
    (ij : i ≠ j) (jr : j ≠ r) (a : atOld w.1 i (omega M))
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S m) w o) :
    Positive B v (basePoint i j r) o := by
  obtain ⟨u,hit,z⟩ := installOld (x := beta (num 0)) w.1 (exLow lo).1
    ⟨w.1.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos w.1.front.start)⟩
  have edit : Update (Env.edit (finite g p) d) j w (u,w.2) := ⟨hit,rfl⟩
  obtain ⟨y,step,last⟩ := edit.lift path
  have low := (exLow lo).2
  exact f.exHere hi lo last (f.bothHere hi low
    (bk.emptyAfter f hi pos (conjLow low).1 jr z step)
    (bk.betaInside (w := y) f (conjLow low).2 ((a.edit hit ij).later step.1) (z.later step.1)))

theorem Book.successorAfter (pos : lt (num 0) h) (lo : lt (quant r (succTest j k r)) d)
    (jr : j ≠ r) (kr : k ≠ r) (a : Digit J w j n) (b' : atOld w.1 k (beta (S n)))
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 3) w o) :
    Positive B v (quant r (succTest j k r)) o := by
  let D := atFixed c g p d k (beta (S n)) (fun _ hs row => Names.betaPush pos hs row _)
  rw [numeral 2,numeral 1,numeral 0] at path
  apply f.allAfter hi lo path
  intro x y z move step alt no
  have fixed : atOld x.1 k (beta (S n)) := D.cov (w := w.1) (v := x.1) move.1 b'
  obtain ⟨t,rest,_⟩ := alt.lift step
  exact bk.succAgainst (w := y) (o := t) f hi pos (subLow lo)
    ((a.move pos move).edit alt jr) (fixed.edit alt.1 kr) rest no

theorem Book.nextAfter (pos : lt (num 0) h) (lo : lt (nextPoint i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : atOld w.1 i (omega M)) (b' : Digit J w j n)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 4) w o) :
    Positive B v (nextPoint i j k r) o := by
  obtain ⟨mid,first,tail⟩ := Frame.parts (i := 1) (j := 3) path
  have mono := succ_le_of_lt ((Point.forward first.1 zero_lt_one).before (zero_le _) (zero_le _))
  obtain ⟨u,hit,succ⟩ := installOld (x := beta (S n)) mid.1 (exLow lo).1
    ⟨mid.1.front.bound (zero_le _),(Names.betaNext b'.1.2).1.mono mono mono⟩
  have edit : Update (Env.edit (finite g p) d) k mid (u,mid.2) := ⟨hit,rfl⟩
  obtain ⟨y,step,last⟩ := edit.lift tail
  have low := (exLow lo).2
  rw [numeral 0] at first
  exact f.exHere hi lo last (f.bothHere hi low
    (bk.successorAfter f hi pos (conjLow low).1 jr kr ((b'.later first).edit edit jk) succ step)
    (bk.betaInside (w := y) f (conjLow low).2 (((a.later first.1).edit hit ik).later step.1)
      (succ.later step.1)))

theorem Book.closureAfter (pos : lt (num 1) h) (lo : lt (closure i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : atOld w.1 i (omega M))
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 5) w o) :
    Positive B v (closure i j k r) o := by
  let D := atFixed c g p d i (omega M) (fun _ hs row => Names.omegaPush pos hs row)
  rw [numeral 4] at path
  apply f.allAfter hi lo path
  intro x y z move step edit no
  have fixed : atOld x.1 i (omega M) := D.cov (w := w.1) (v := x.1) move.1 a
  have old := fixed.edit edit.1 ij
  have low := subLow lo
  obtain ⟨yes,bad⟩ := (f.indicated hi y low).2.mp no
  obtain ⟨n,digit⟩ := bk.digitAt (w := y) f (argL low) old yes
  obtain ⟨t,rest,_⟩ := edit.lift step
  have out := bk.nextAfter (w := y) (o := t) f hi (lt_trans zero_lt_one pos)
    (argR low) ik jk jr kr old digit rest
  have large : le (add (spanSize (S K)) (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have law := argR low
  exact f.noBoth hi (bk.leaves (finite g p) d) t law out
    ((Further.step large rest).carry large (f _ law).2.1 (Rank.fits law).2 bad)

theorem Book.infinityAt (pos : lt (num 1) h) (lo : lt (inductiveSet i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 5) (inductiveSet i j k r) := by
  refine ⟨lo,?_⟩
  intro w o path no
  obtain ⟨u,hit,old⟩ := installOld (x := omega M) w.1 (exLow lo).1
    ⟨w.1.front.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le pos w.1.front.start)⟩
  have edit : Update (Env.edit (finite g p) d) i w (u,w.2) := ⟨hit,rfl⟩
  obtain ⟨y,step,last⟩ := edit.lift path
  have low := (exLow lo).2
  refine f.byWitness hi (bk.leaves (finite g p) d) lo path last ?_ no
  apply f.bothHere hi low
  · rw [numeral 4] at step
    exact bk.baseAfter f hi (lt_trans zero_lt_one pos) (conjLow low).1 ij jr old step
  exact bk.closureAfter f hi pos (conjLow low).2 ij ik jk jr kr old step

theorem Book.infinityRate (pos : lt (num 1) h)
    (lo : lt (num LTF.B.ZAx.infinity.form.code) d) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 5)
      (num LTF.B.ZAx.infinity.form.code) := by
  have code : (num LTF.B.ZAx.infinity.form.code : M) =
      inductiveSet (num 6) (num 4) (num 5) (num 7) := H6.Free.Infinity.label
  rw [code] at lo ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  apply bk.infinityAt f hi pos lo <;> exact ne (by decide)

#print axioms Lines.bothHere
#print axioms Lines.exHere
#print axioms Book.closureAfter
#print axioms Book.infinityRate
end LTF.TOP3.Command.Age.Matrix
