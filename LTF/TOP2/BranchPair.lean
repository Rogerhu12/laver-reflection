import LTF.TOP2.BranchCouple

/-!
# The literal pair line costs three physical and stack steps

Select the witness after the first step. Use the second to open
an arbitrary counterexample at a moved point and the third to
certify the strict inequality between the two guard indices.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded couple pairFamily Following trackName enter)
open Heredity.Expiry (Tri slots finite restrictedLocal CoupleAt makeCouple)
open Relative (Look Scale spanSize)
open Names (holds pairBody pairCode)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n v l H X K B d : M}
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

theorem Book.pairAfter (lo : lt (quant r (pairBody i j k r)) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (a : At d b w.1.arg i x) (e : At d b w.1.arg j y)
    (rep : CoupleAt w.1 x y z) (kept : trackName w.1 rep.1 k k u.1)
    (step : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 2) u o) :
    Positive B v (quant r (pairBody i j k r)) o := by
  rw [numeral 1,numeral 0] at step
  apply f.allAfter hi lo step
  intro r' s' t' moved path change no
  obtain ⟨q,tr⟩ := (trackName w.1 rep.1 k k).cov (w := u.1) (v := r'.1) moved.1 kept
  obtain ⟨t'',path',_⟩ := change.lift path
  exact bk.pairAgainst (w := w) (u := s') (o := t'') f hi (subLow lo) ik jk ir jr
    a e rep (tr.atArg kr change.1 rfl) path' no

theorem Book.pairAt (lo : lt (pairCode i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 3) (pairCode i j k r) := by
  have high : le (add (spanSize (S K)) (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have h := subLow lo
  have a := subLow h
  apply generalizeAt f high lo (Rank.fits lo)
  apply generalizeAt f high h (Rank.fits h)
  refine ⟨a,?_⟩
  intro w o path no
  obtain ⟨mid,first,tail⟩ := Frame.parts (i := 1) (j := 2) path
  have bound : le (num 2) H := by
    rw [numeral 1,numeral 0]
    exact le_trans (Scale.incLe (Relative.spanStart _)) (succ_le_of_lt J.high)
  have edge := Point.forward first.1 zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (edge.dst.bound (zero_le _))
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨x,left⟩ := good.get (varLow lo)
  obtain ⟨y,right⟩ := good.get (varLow h)
  obtain ⟨z,rep⟩ := makeCouple w.1 bound small (good.ok left) (good.ok right)
  obtain ⟨u,alt,kept⟩ := enter w.1 rep.1 first.1 k (exLow a).1
  have change : Update (Env.edit (finite g p) d) k mid (u,mid.2) := ⟨alt,rfl⟩
  obtain ⟨t',target,last⟩ := change.lift tail
  exact f.byWitness hi (bk.leaves (finite g p) d) a path last
    (bk.pairAfter (w := w) (u := (u,mid.2)) (o := t') f hi (exLow a).2 ik jk ir jr kr
      left right rep kept target) no

theorem Book.pairRate (lo : lt (num LTF.B.ZAx.pair.form.code) d) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 3)
      (num LTF.B.ZAx.pair.form.code) := by
  have code : (num LTF.B.ZAx.pair.form.code : M) = pairCode (num 0) (num 1) (num 2) (num 3) :=
    H6.Literal.pairLabelCode
  rw [code] at lo ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  exact bk.pairAt f hi lo (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide))

#print axioms Book.pairAt
#print axioms Book.pairRate
end LTF.TOP3.Command.Age.Matrix