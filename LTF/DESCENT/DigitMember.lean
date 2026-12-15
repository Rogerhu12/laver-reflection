import LTF.DESCENT.DigitExtra
import LTF.TOPJOIN.Levels

/-! All three digits fit in the translated zeroth column. The next
column therefore has room for the two nested ordered pairs. Their
representatives agree with the assigned pair by full congruence. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

open Names (Ok beta)
open Graph (plusSix beforeSix)

private theorem stride {C : M → M} (f : Front s h H C)
    (m : Nat) (l : le (num m) H) : le (add (C (num 0)) (num m)) (C (num m)) := by
  induction m with
  | zero => rw [add_zero]; exact le_refl _
  | succ m ih =>
    rw [numeral m] at l
    rw [numeral m,add_succ]
    exact succ_le_of_lt (lt_of_le_of_lt (ih (le_trans (le_of_lt (lt_succ_self _)) l))
      (f.inc (lt_succ_self _) l))

private theorem room {C D : M → M} (a : Edge T h H C D) (tall : le (num 12) H) :
    le (plusSix (plusSix (C (num 0)))) (D (num 0)) := by
  rw [TOPJOIN.plusSixEq,TOPJOIN.plusSixEq,add_assoc,← num_add]
  exact le_trans (stride a.src 12 tall) (le_of_lt (a.before tall (zero_le _)))

theorem makeEntry (g : Graded P raw rank s) (p : Env.Finite P b)
    (base : le h u) (gap : le (plusSix (plusSix u)) v)
    (small : lt v s) (ox : Ok s u (beta x)) (oy : Ok s u (beta y))
    (oz : Ok s u (beta z)) :
    ∃ a r, Ok s v (beta x) ∧ Ok s v (beta y) ∧ Ok s v (beta z) ∧
      Graph.Ordered g p v (beta x) (beta y) r ∧ Graph.Ordered g p v r (beta z) a := by
  have hi := le_trans (beforeSix _) gap
  have mid := lt_of_le_of_lt hi small
  have l := le_trans (beforeSix _) hi
  obtain ⟨r,m⟩ := Graph.makeOrdered (oldPresent g p ox) (oldPresent g p oy)
    base (le_refl (plusSix u)) mid
  obtain ⟨a,n⟩ := Graph.makeOrdered m.ok
    ((slots g p).extend (oldPresent g p oz) (beforeSix _) mid)
    (le_trans base (beforeSix _)) gap small
  exact ⟨a,r,⟨small,ox.2.mono l l⟩,⟨small,oy.2.mono l l⟩,
    ⟨small,oz.2.mono l l⟩,orderedRaise m hi small,n⟩

variable {ix iy iz u' tmp a : M} {K : Kit L g p}

theorem slotBeta (a : At w i x) (q : SlotAt w i u) :
    Full p raw (w.point.col (num 0)) u (beta x) := by
  obtain ⟨_,z,t,e⟩ := a
  rw [q.unique t]
  exact e

theorem graphMember (pos : lt (num 0) h) (tall : le (num 12) H) (pin : Pin K w)
    (tag : le i (num 2)) (graph : SlotAt w (graphSlot i) r) (e : Act i x y z)
    (a : At w ix x) (b : At w iy y) (c : At w iz z)
    (ax : Early pos ix w) (ay : Early pos iy w) (az : Early pos iz w)
    (m : Graph.Ordered g p (w.point.col (num 0)) u v tmp)
    (n : Graph.Ordered g p (w.point.col (num 0)) tmp u' f)
    (sx : SlotAt w ix u) (sy : SlotAt w iy v) (sz : SlotAt w iz u') :
    presentIn p raw (w.point.col (num 0)) f r := by
  have hr := height tall
  have one : lt (num 1) w.point.time := lt_trans (num_lt.mpr (by decide : 1 < 3)) pin.1
  have final := w.earlier one
  have earlier : Edge T h H (w.atTime (num 0)) (w.atTime (num 1)) :=
    (L.edge _ _ zero_lt_one (le_trans (le_of_lt one) w.point.bound)).map final.src.top
  have zero := earlier.src.bound (zero_le _)
  have init := lt_of_lt_of_le pos earlier.src.start
  have ok (j : M) (fit : Names.Fits (w.atTime (num 0) (num 0)) j) :
      Ok s (w.atTime (num 0) (num 0)) (beta j) :=
    ⟨zero,Names.ordFits _ init fit⟩
  obtain ⟨q,r',ox,oy,oz,m',n'⟩ := makeEntry g p earlier.src.start
    (room earlier tall) (earlier.dst.bound (zero_le _))
    (ok _ (ax.fit hr a)) (ok _ (ay.fit hr b)) (ok _ (az.fit hr c))
  have small := final.dst.bound (zero_le _)
  have l := le_of_lt (final.before (zero_le _) (zero_le _))
  apply (pin.read tag graph).mpr
  exact ⟨q,⟨x,y,z,r',e,ox,oy,oz,m',n'⟩,orderedFull n (orderedRaise n' l small)
    (orderedFull m (orderedRaise m' l small) (slotBeta a sx) (slotBeta b sy)) (slotBeta c sz)⟩

#print axioms graphMember
end LTF.DESCENT.Digit
