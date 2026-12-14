import LTF.TOP2.BranchGuard

/-!
# A shared representative refutes the disjointness test

Along any positive interval the zeroth observation index strictly
decreases. A membership comparison at the later index therefore
transfers through an equality at the earlier index. Use the same
image of the old member on both sides of the disjointness clause.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Relative (Look Scale Trace spanSize)
open Names (holds)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n m v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {L : Series T h H l}
  {p : Env.Finite P b} {A : Look P raw} {R : Rows P raw}
  {J : Scale L R A (S K)} {U : M → M → Prop}
  {w o : StateAt L (Env.slots p d) K (S (peak d))}

def disjointAt (i j k : M) := quant k (arrow (holds k j) (opposite (holds k i)))

private theorem decreases {u t a e : M} (u₀ : Stack.Live K j u) (t₀ : Stack.Live K j t)
    (r : Stack.Link (num 0) j u a) (s : Stack.Link (num 0) j t e)
    (step : Stack.Walk j (S n) u t) : lt e a := by
  obtain ⟨q,rfl,g⟩ := s
  obtain ⟨m,eq,p⟩ := r
  have h : q = m := add_left_cancel eq
  subst m
  obtain ⟨k,w,_⟩ := Stack.projects K (num 0) q u t a e n u₀ t₀ p g step
  rw [Stack.walkZero.mp w,succ_add]
  exact lt_succ.mpr (le_add_left ..)

variable (bk : Book J U)
  (f : Lines L (Env.edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f hi

private theorem intersects (lo : lt (disjointAt i j k) d)
    (ik : i ≠ k) (jk : j ≠ k)
    (a : At d b w.1.arg i y) (t : At d b w.1.arg j z)
    (idx : Index w m) (member : raw (w.1.col (num 0)) x y)
    (other : (J.mem m).holds (x,z) w.1.col) :
    Negative B v (disjointAt i j k) w := by
  have good : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨arg,ok,off,hx⟩ := Env.install p good (varLow lo) (R.member (good.ok a) member)
  let pt : Point L (Env.slots p d) :=
    ⟨w.1.col,w.1.time,arg,w.1.bound,w.1.src,w.1.front,ok⟩
  let u : StateAt L (Env.slots p d) K (S (peak d)) := (pt,w.2)
  have low := subLow lo
  have small := le_trans (indexBound idx) (le_of_lt (lt_succ_self _))
  have hit := J.hit small (sight (w := w) (J.low small)) (good.ok a) member
  refine (f.instanceAt w lo (wideOf hi lo)).mpr ⟨u,⟨⟨rfl,rfl,off⟩,rfl⟩,?_⟩
  apply (f.indicated hi u low).2.mpr
  exact ⟨(bk.memHere (w := u) f (argL low) idx hx ((off _ jk _).mp t)).mpr other,
    (f.flipped u (argR low) (wideOf hi (argR low))).2.mpr
      ((bk.memHere (w := u) f (insideNeg (argR low)) idx hx ((off _ ik _).mp a)).mpr hit)⟩

theorem Book.overlap (lo : lt (disjointAt i j k) d) (ik : i ≠ k) (jk : j ≠ k)
    (a : At d b w.1.arg i y) (t : At d b w.1.arg j z)
    (member : raw (w.1.col (num 0)) x y)
    (loop : (J.mem K).holds (x,x) w.1.col)
    (idx : Index w m) (eq : (J.level m).holds (z,x) w.1.col)
    (step : (Space L (Env.slots p d) K (S (peak d))).Step (S n) w o)
    (yes : Positive B v (disjointAt i j k) w) : False := by
  obtain ⟨q,seen⟩ := Stack.link (zero_le _) o.2.property
  have gap := decreases w.2.property o.2.property idx seen step.2
  have good : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have y₀ := good.ok a
  have x₀ := R.member y₀ member
  have z₀ := good.ok t
  have low := le_trans (indexBound idx) (le_of_lt (lt_succ_self _))
  have h := le_of_lt (lt_succ_self K)
  have edge := J.restrictMem h (indexBound (w := o) seen) (sight (w := w) (J.low h)) x₀ x₀ loop
  have sym := J.symm low (sight (w := w) (J.low low)) z₀ x₀ eq
  obtain ⟨j',G,row,tr,hit⟩ := J.rightArg low gap (Trace.ofStep step.1) x₀ x₀ z₀ sym edge
  obtain ⟨pt,_,_,col,_,arg,_⟩ := tr.realize (tr.okAt (P := Env.slots p d) w.1.valid row)
  let u : StateAt L (Env.slots p d) K (S (peak d)) := (pt,o.2)
  have large : le (add (spanSize (S K)) (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have later : Further (spanSize (S K)) w u := by
    refine ⟨(Stack.ordered K (S (peak d))).walk (n := S n) (x := w.2) (y := o.2) step.2,?_⟩
    intro D yes
    change D.holds pt.arg pt.col
    rw [arg,col]
    exact D.move (w.1.front.cut large) w.1.valid row (tr.start.bound large) yes
  have read {i a} (atSlot : At d b w.1.arg i a) :
      At d b u.1.arg i (P.push j' a) := by
    change At d b pt.arg i _
    rw [arg]
    exact Env.moved p good row (tr.start.bound (zero_le _)) atSlot
  apply f.noBoth hi (bk.leaves p d) u lo (later.carry large (f _ lo).1.1 (Rank.fits lo).1 yes)
  apply intersects (w := u) (x := P.push j' x) bk f hi lo ik jk (read a) (read t) seen
  · change raw (pt.col (num 0)) _ _
    rw [col]
    exact R.move y₀ row (tr.start.bound (zero_le _)) member
  change (J.mem q).holds _ pt.col
  rw [col]
  exact hit

#print axioms Book.overlap
end LTF.TOP3.Command.Age.Matrix
