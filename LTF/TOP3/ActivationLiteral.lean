import LTF.TOP3.ActivationChain
import LTF.TOP3.ActivationChoice
import LTF.TOP3.SeparationIff
import LTF.TOP3.NameDouble

/-! Pairing at a column of the checked trial. The tuple predates the
body test. After any allowed shift the very same output has precisely
the two moved entries. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable {rank : M → M}

open Names (pairBody pairCode)

variable (tbl : Good L (Env.edit p d) (Env.atom L d b raw) v d) (hi : lt d H)
include tbl

theorem posEq (low : lt (equal i k) d)
    (xi : Env.At d b w.arg i x) (xk : Env.At d b w.arg k y) :
    (CheckAt L p v hi (equal i k)).pos w ↔ x = y := by
  obtain ⟨r,row,src⟩ := w.src
  have f := w.active (le_of_lt (affordable hi low)) row src
  rw [CheckAt,tbl.pos hi low w row src,Env.eqAt tbl low f]
  exact ⟨fun ⟨_,a,c⟩ => (Env.Good.unique w.valid xi a).trans (Env.Good.unique w.valid c xk),
    fun e => ⟨x,xi,by rw [e]; exact xk⟩⟩

theorem pairCheck (lo : lt (pairBody i j k n) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ n) (jr : j ≠ n)
    (a : Env.At d b w.arg i x) (a' : Env.At d b w.arg j y)
    (o : Following w q k n u r)
    (reads : ∀ j' v' x', Row T h j' → le (T.action j' (S (w.col H))) v' → lt v' s →
      (raw v' x' (P.push j' q) ↔ P.push j' x = x' ∨ P.push j' y = x')) :
    (CheckAt L p v hi (holds n k)).pos u ↔
      (CheckAt L p v hi (equal n i)).pos u ∨ (CheckAt L p v hi (equal n j)).pos u := by
  have m := (iffLow lo).1
  obtain ⟨w',e⟩ := Env.Good.get u.valid (Names.lhs (j := 1) k m)
  have f := disjLow (iffLow lo).2
  unfold CheckAt
  rw [positiveMem tbl hi m e o.value,reads r _ _ o.row o.fits (u.front.bound (zero_le _))]
  exact or_congr
    (eq_comm.trans (posEq tbl hi f.1 e (o.kept i ik ir _ a)).symm)
    (eq_comm.trans (posEq tbl hi f.2 e (o.kept j jk jr _ a')).symm)

variable (g : Activated P raw rank s)
  (logic : Logic d (Test.top (Point.frame L (Env.slots p d))) (CheckAt L p v hi) (Env.edit p d).under)
include g logic

theorem pairOpen (lo : lt (pairCode i j k n) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ n) (jr : j ≠ n) (kr : k ≠ n) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame L (Env.slots p d))) (CheckAt L p v hi)
      (num 11) (pairCode i j k n) := by
  apply logic.validAll (k := 10) lo
  apply logic.validAll (k := 9) (subLow lo)
  apply validAt
  intro w z e
  obtain ⟨m,first,last⟩ := Frame.parts (i := 1) (j := 8) e
  have a := Point.forward first zero_lt_one
  have low := w.front.mono (zero_le _) (le_refl _)
  have hi' := le_trans w.front.start low
  have last' := lt_of_le_of_lt (succ_le_of_lt a.sep) (m.front.bound (zero_le _))
  obtain ⟨x,ax⟩ := Env.Good.get w.valid (varLow lo)
  obtain ⟨y,ay⟩ := Env.Good.get w.valid (varLow (subLow lo))
  obtain ⟨q,o,reads⟩ := Activated.pair p g hi' last'
    (P.extend (Env.Good.ok w.valid ax) low w.front.top)
    (P.extend (Env.Good.ok w.valid ay) low w.front.top)
  have h := subLow (subLow lo)
  obtain ⟨m',hit,atPair⟩ := enter w o first k (exLow h).1
  apply logic.exLater (k := 6) h last hit
  intro u step
  apply logic.allYes (k := 5) (D := trackName w o k k) (exLow h).2 step atPair
  rintro w' z' tbl' path ⟨j',f⟩ change
  apply logic.choiceAt (D := trackName w o k n) (subLow (exLow h).2) _
    ⟨j',f.atArg kr change rfl⟩ path
  rintro a ⟨r,c⟩
  exact pairCheck tbl hi (subLow (exLow h).2) ik jk ir jr ax ay c reads

theorem pairClosed (lo : lt (num B.ZAx.pair.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame L (Env.slots p d))) (CheckAt L p v hi)
      (num 11) (num B.ZAx.pair.form.code) := by
  have eq : (num B.ZAx.pair.form.code : M) = pairCode (num 0) (num 1) (num 2) (num 3) :=
    H6.Literal.pairLabelCode
  rw [eq] at lo ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro u z step bad
  exact pairOpen tbl hi g logic lo (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) step bad

#print axioms pairClosed
end LTF.TOP3.Command.Heredity
