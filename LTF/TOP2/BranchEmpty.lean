import LTF.TOP2.BranchQuantifier
import LTF.TOP3.FullFixed

/-!
# The empty set at one dynamic step

Install the old numeral zero before the transition. The moved
counterexample would have a raw member of that very numeral.
The membership test may use any comparison level.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri slots finite atOld atFixed installOld)
open Relative (Look Scale spanSize)
open Names (holds beta)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y n v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H) (pos : lt (num 0) h)
include bk f hi pos

theorem Book.emptyAfter (lo : lt (quant k (opposite (holds k i))) d) (ne : i ≠ k)
    (old : atOld w.1 i (beta (num 0)))
    (step : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S n) w o) :
    Positive B v (quant k (opposite (holds k i))) o := by
  let D := atFixed c g p d i (beta (num 0)) (fun _ hs r => Names.betaPush pos hs r _)
  apply f.allAfter hi lo step
  intro r u t moved _ alt no
  have kept : atOld r.1 i (beta (num 0)) :=
    D.cov (w := w.1) (v := r.1) moved.1 old
  have here : atOld u.1 i (beta (num 0)) := kept.edit alt.1 ne
  have yes := (f.flipped u (subLow lo) (wideOf hi (subLow lo))).2.mp no
  obtain ⟨x,read⟩ := Env.Good.get u.1.valid (varLow lo)
  obtain ⟨q,link⟩ := Stack.link (zero_le _) u.2.property
  obtain ⟨y,hit,_⟩ := (bk.memHere (w := u) f (insideNeg (subLow lo)) link read here.1).mp yes
  exact H6.History.empty y ((g.base.entry here.2 y).mp hit).2

theorem Book.emptyCodeAt (lo : lt (existsC i (quant k (opposite (holds k i)))) d)
    (ne : i ≠ k) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 1)
      (existsC i (quant k (opposite (holds k i)))) := by
  refine ⟨lo,?_⟩
  intro w o path no
  obtain ⟨u,alt,old⟩ := installOld (x := beta (num 0)) w.1 (exLow lo).1
    ⟨w.1.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos w.1.front.start)⟩
  have change : Update (Env.edit (finite g p) d) i w (u,w.2) := ⟨alt,rfl⟩
  rw [numeral 0] at path
  obtain ⟨z,edge,edit⟩ := change.lift path
  exact f.byWitness hi (bk.leaves (finite g p) d) lo path edit
    (bk.emptyAfter f hi pos (exLow lo).2 ne old edge) no

theorem Book.emptyRate (lo : lt (num LTF.B.ZAx.empty.form.code) d) :
    RateCost c.series (finite g p) K (S (peak d)) d B v (num 1)
      (num LTF.B.ZAx.empty.form.code) := by
  have code : (num LTF.B.ZAx.empty.form.code : M) =
      existsC (num 0) (quant (num 7) (opposite (holds (num 7) (num 0)))) :=
    H6.Literal.emptyLabelCode
  rw [code] at lo ⊢
  exact bk.emptyCodeAt f hi pos lo
    (fun h => (show (0 : Nat) ≠ 7 by decide) (num_inj.mp h))

#print axioms Book.emptyAfter
#print axioms Book.emptyRate
end LTF.TOP3.Command.Age.Matrix