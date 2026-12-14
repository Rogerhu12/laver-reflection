import LTF.TOP2.BranchSingleton
import LTF.TOP2.BranchOrigin
import LTF.H6.Foundation

/-!
# Four steps to a negative reading of the fixed Foundation line

The first physical step puts K + 1 below the actual zeroth
coordinate. The next step admits its singleton. The final two
steps exclude every possible minimal member, even at assignments
reached by a nonidentity row.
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

private theorem heightAt (w : Point c.series (Env.slots (finite g p) d)) :
    le H (w.col H) := by
  obtain ⟨j,row,col⟩ := w.src
  let Q (i : M) := le i H → ∀ y, Coord c.series w.time j i y → le i y
  have defn : Definable Q := by
    unfold Definable Q le
    repeat' first
      | apply app₄ (coordDef c)
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  have read (i : M) : Coord c.series w.time j i (w.col i) :=
    ⟨row.small,by rw [col] <;> rfl⟩
  suffices Q H from this (le_refl _) _ (read H)
  apply induction_on H defn
  · exact fun _ _ _ => zero_le _
  intro i ih top y coord
  rw [← coord.2,(read (S i)).2]
  exact succ_le_of_lt (lt_of_le_of_lt
    (ih (le_trans (le_of_lt (lt_succ_self _)) top) _ (read i))
    (w.front.inc (lt_succ_self _) top))

private theorem readyBox (pos : lt (num 1) h) (large : lt (spanSize (S K)) H)
    (low : lt i d)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 2) w u) :
    ∃ z y, Update (Env.edit (finite g p) d) i u z ∧ Single z i y := by
  obtain ⟨mid,first,last⟩ := Frame.parts (i := 1) (j := 1) path
  have gap := (Point.forward first.1 zero_lt_one).sep
  have a : le (S K) (spanSize (S K)) :=
    le_trans (le_add_right ..) (le_of_lt (lt_succ_self _))
  have fit := Names.oldFits
    (lt_of_le_of_lt (le_trans a (le_of_lt large)) (lt_of_le_of_lt (heightAt w.1) gap))
  have depth := (Relative.Block.visible pos mid.1.front fit).2
  obtain ⟨y,box,pair⟩ := Names.pairing depth depth
  have mono := succ_le_of_lt ((Point.forward last.1 zero_lt_one).before (zero_le _) (zero_le _))
  obtain ⟨z,alt,assigned⟩ := installOld (x := y) u.1 low
    ⟨u.1.front.bound (zero_le _),box.mono mono mono⟩
  refine ⟨(z,u.2),y,⟨alt,rfl⟩,assigned,?_,pair⟩
  change Names.Fits (z.col (num 0)) _
  rw [← alt.2.1]
  exact fit.mono (le_trans (le_of_lt (lt_succ_self _)) mono)

def foundationLine (i j k r : M) :=
  quant i (arrow (existsC r (holds r i)) (existsC j (minimalAt i j k)))

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f hi

private theorem nonemptyHere (pos : lt (num 1) h) (lo : lt (existsC r (holds r i)) d)
    (ir : i ≠ r) (a : Single w i y) : Positive B v (existsC r (holds r i)) w := by
  obtain ⟨z,alt,hx⟩ := installOld w.1 (exLow lo).1 (Relative.Block.visible pos w.1.front a.fit)
  let u : StateAt c.series (Env.slots (finite g p) d) K (S (peak d)) := (z,w.2)
  have edit : Update (Env.edit (finite g p) d) r w u := ⟨alt,rfl⟩
  have box := a.edit edit ir
  obtain ⟨m,idx⟩ := Stack.link (zero_le _) u.2.property
  have low := le_trans (indexBound (w := u) idx) (le_of_lt (lt_succ_self _))
  apply f.exHere hi lo edit
  exact (bk.memHere (w := u) f (exLow lo).2 idx hx.1 box.arg.1).mpr
    (J.hit low (sight (w := u) (J.low low)) (oldPresent g p box.arg.2)
      ((box.only pos _).mpr rfl))

theorem Book.foundationAfter (pos : lt (num 1) h) (lo : lt (foundationLine i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 4) w o) :
    Negative B v (foundationLine i j k r) o := by
  obtain ⟨mid,initial,rest⟩ := Frame.parts (i := 2) (j := 2) path
  obtain ⟨z,y,edit,a⟩ := readyBox pos J.high (varLow lo) initial
  obtain ⟨t,last,finalEdit⟩ := edit.lift rest
  have low := subLow lo
  have none := bk.noneAfter f hi pos (argR low) ij ik jk a last
  rw [numeral 1] at last
  refine (f.instanceAt o lo (wideOf hi lo)).mpr ⟨t,finalEdit,?_⟩
  exact (f.indicated hi t low).2.mpr
    ⟨nonemptyHere bk f hi pos (argL low) ir (a.later last),none⟩

theorem Book.foundationNegative (pos : lt (num 1) h)
    (lo : lt (num LTF.B.ZAx.foundation.form.code) d)
    (path : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (num 4) w o) :
    Negative B v (num LTF.B.ZAx.foundation.form.code) o := by
  have code : (num LTF.B.ZAx.foundation.form.code : M) =
      foundationLine (num 0) (num 1) (num 2) (num 7) := H6.Free.Foundation.label
  rw [code] at lo ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  exact bk.foundationAfter f hi pos lo (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) path

#print axioms Book.foundationNegative
end LTF.TOP3.Command.Age.Matrix
