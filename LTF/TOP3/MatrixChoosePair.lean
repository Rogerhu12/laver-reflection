import LTF.TOP3.MatrixPairRead

/-! From a pair installed in the old support, every future
universal challenge sees the corresponding two moved entries.
Only the innermost comparison index changes during the last step. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity
open Names (pairBody pairCode)
variable {rank : M → M} {G : Graded P raw rank s}
  {I : Scale C.series (Expiry.restrictedRows G p) (Expiry.look G p) (S K)}
  {w z : StateAt C.series (slots (Expiry.finite G p) d) K (S (peak d))}
  {r₀ q V₀ : M}

variable (book : Book I U)
  (g : Lines C.series (edit (Expiry.finite G p) d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

theorem pairAnswer (l : lt (quant r₀ (pairBody i j r r₀)) d)
    (ir : i ≠ r₀) (jr : j ≠ r₀) (kr : r ≠ r₀)
    (rep : Expiry.Represents G p V₀ (couple (Expiry.slots G p) V₀ x y) u)
    (old : (Expiry.slots G p).ok V₀ x) (old' : (Expiry.slots G p).ok V₀ y)
    (fit : le (S V₀) (w.1.col (num 0)))
    (a : Loaded (Expiry.finite G p) w i x) (b₀ : Loaded (Expiry.finite G p) w j y)
    (f : Loaded (Expiry.finite G p) w r u)
    (step : (Space C.series (slots (Expiry.finite G p) d) K (S (peak d))).Step (num 2) w z) :
    Positive B v (quant r₀ (pairBody i j r r₀)) z := by
  apply Classical.byContradiction
  intro bad
  rw [numeral 1,numeral 0] at step
  obtain ⟨t,s₀,t₀,act,upd,path,no⟩ := g.openAll hi l step bad
  obtain ⟨q,m⟩ := Shift.move act
  have high : le (T.action q (S V₀)) (s₀.1.col (num 0)) := by
    rw [← upd.1.2.1,m.2.1]
    exact T.act_mono fit
  obtain ⟨k,r⟩ := Stack.link (zero_le _) s₀.2.property
  have seen := representedPair (C := C) (w := s₀) book rep old old' m.1 high r
  exact pairClash book g hi (subLow l) ((a.shift m).stay upd ir)
    ((b₀.shift m).stay upd jr) ((f.shift m).stay upd kr) r seen path no

theorem choosePair (l : lt (existsC r (quant r₀ (pairBody i j r r₀))) d)
    (ik : i ≠ r) (jk : j ≠ r) (ir : i ≠ r₀) (jr : j ≠ r₀) (kr : r ≠ r₀)
    (a : Loaded (Expiry.finite G p) w i x) (b₀ : Loaded (Expiry.finite G p) w j y)
    (step : (Space C.series (slots (Expiry.finite G p) d) K (S (peak d))).Step (num 3) w z)
    (no : Negative B v (existsC r (quant r₀ (pairBody i j r r₀))) w) : False := by
  obtain ⟨t,head,tail⟩ := Frame.parts (i := 1) (j := 2) step
  rw [numeral 0] at head
  have edge := (Trace.ofStep (u := w.1) (v := t.1) (n := S (num 0)) head.1).forward
  have fit := succ_le_of_lt (edge.before (le_refl _) (zero_le _))
  have bound : le (num 2) H := by
    rw [numeral 1,numeral 0]
    have k := hi
    rw [add_comm] at k
    exact le_trans (Scale.incLe (Scale.incLe (zero_le _))) (le_trans (le_add_right ..) k)
  have lim := t.1.front.bound (zero_le _)
  obtain ⟨q,rep⟩ := Expiry.makeCouple (c := C) (g := G) (p := p) (d := d) w.1 bound
    (lt_of_le_of_lt fit lim) a.ok b₀.ok
  obtain ⟨u,k,read⟩ := install (Expiry.finite G p) t (exLow l).1
    ((Expiry.slots G p).extend rep.1 fit lim)
  obtain ⟨v,path,upd⟩ := k.lift tail
  apply g.existsFails hi z (book.leaves (Expiry.finite G p) d) l (g.advanceNeg hi l step no) upd
  have sm := w.1.front.mono (zero_le _) (le_refl _)
  have size : le (S (w.1.col H)) (u.1.col (num 0)) := by rw [← k.1.2.1]; exact fit
  exact pairAnswer (C := C) book g hi (exLow l).2 ir jr kr rep
    ((Expiry.slots G p).extend a.ok sm w.1.front.top)
    ((Expiry.slots G p).extend b₀.ok sm w.1.front.top)
    size ((a.step head).stay k ik) ((b₀.step head).stay k jk) read path

#print axioms pairAnswer
#print axioms choosePair
end LTF.TOP3.Command.Age.Matrix
