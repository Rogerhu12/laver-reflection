import LTF.TOP3.DigitRead
import LTF.TOP3.RelativeReturn

/-! A numeral that becomes available after the selecting column
can be read on a return row. The support and its successor are
kept separate from the first coordinate used for the numeral. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

variable {F : M → M} {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {H' : M} {L : Series T h H' l} {J : Scale L R K N}

theorem Chosen.returned (a : Chosen g p U E Q y)
    (w : Row T h j) (r : Row T h q) (c : Compose T q j k)
    (size : le (T.action j (S E)) u) (m : lt (T.action q u) s)
    (fit : Fits (T.action k U) i) (yes : Q k i) :
    raw (T.action q u) (beta i) (P.push q (P.push j y)) := by
  have b : le (T.action k (S E)) (T.action q u) := by
    rw [c.action]
    exact T.act_mono size
  have small := lt_of_le_of_lt b m
  rw [P.mul a.row.1 r w c small]
  exact (a.row.2 _ _ _ (c.row r w) b m).mpr
    ⟨c.row r w,lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self E))) small,i,rfl,fit,yes⟩

theorem Chosen.turn (a : Chosen g p (F (num 0)) E Q y)
    (f : Selection T h E Q)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (hr : lt u H) (fit : Fits (C (num 0)) i) (yes : Q j i) :
    ∃ q, Row T h q ∧ lt (T.action q (C u)) s ∧
      raw (T.action q (C (num 0))) (beta i) (P.push q (P.push j y)) := by
  obtain ⟨q,k,b⟩ := Relative.returning row edge hr
  have small := lt_of_le_of_lt
    (T.act_mono (edge.dst.mono (zero_le _) (le_of_lt hr))) b.low
  have m : lt (T.action k E) s := by
    rw [b.comp.action]
    exact lt_of_le_of_lt (T.act_mono (le_trans
      (T.act_mono (le_of_lt (lt_succ_self E))) size)) small
  have fit' : Fits (image T k F (num 0)) i := by
    rw [b.agree _ (zero_le _)]
    exact fit
  exact ⟨_,b.row,b.low,a.returned row b.row b.comp size small fit'
    (f.move row b.row b.comp m yes)⟩

theorem Chosen.noNegative (a : Chosen g p (F (num 0)) E Q y)
    (f : Selection T h E Q) (base : lt (num 0) h)
    (lo : le n N) (seen : Seen L (spanSize n) C)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (hr : lt (S (spanSize n)) H) (fit : Fits (C (num 0)) i) (yes : Q j i)
    (ok : (slots g p).ok (C (num 0)) x)
    (eq : (J.level n).holds (x,beta i) C) :
    ¬ (J.mem n).deny.holds (x,P.push j y) C := by
  intro no
  obtain ⟨q,r,t,hit⟩ := a.turn f row edge size hr fit yes
  have l := edge.dst.bound (zero_le _)
  have k := lt_of_le_of_lt base edge.dst.start
  have u : Ok s (C (num 0)) (beta i) := ⟨l,Names.ordFits _ k fit⟩
  have m := lt_of_le_of_lt
    (T.act_mono (edge.dst.mono (le_of_lt (lt_succ_self _)) (le_of_lt hr))) t
  have e := (J.level n).move (x := (x,beta i)) (seen.front (J.low lo))
    ⟨ok,oldPresent g p u⟩ r m eq
  have v := (seen.front (J.low lo)).map m
  have fix := (g.base.step u r (v.bound (zero_le _))).trans
    (Names.betaPush base (lt_of_le_of_lt edge.dst.start l) r i)
  change (J.level n).holds (P.push q x,P.push q (beta i)) (image T q C) at e
  rw [fix] at e
  exact no q r t ⟨_,hit,e⟩

#print axioms Chosen.noNegative
end LTF.TOP3.Command.Heredity.Expiry.Digits
