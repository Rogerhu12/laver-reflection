/- Adapted for the G14 column construction from LTF/UG3/Cross.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Basic
import LTF.UG2.Column.Membership
import LTF.UG2.Column.Sample

/-! After the first value outside gamma, all later images are strictly
above gamma. Both the crossing value and the later value lie in the
same ordinal eta. No comparison axiom about arbitrary sets is used. -/
namespace LTF.UG2.Column.Cross
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (F D i j small)
open Descent (edge A)
set_option maxRecDepth 8192

def indices := all 34 (imp (mem 34 27) (mem 34 D))

def contained : Rule layered indices := Interpolation.below

def inside := conj (mem 20 27) (mem 21 27)
def monotone := all 20 (all 21 (all 22 (all 23 (imp inside
  (imp (MapCells.pair F) MapCells.result)))))

private def restrict : Rule (conj indices (MapCells.members F)) monotone := by
  let p := conj indices (MapCells.members F)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (imp (mem 20 27) (mem 20 D)) := h.first.inst 20 (by decide)
  have b : Seq [p] (imp (mem 21 27) (mem 21 D)) := h.first.inst 21 (by decide)
  have d : Seq [inside,p] inside := Seq.top
  have u := h.second.spec.spec.spec.spec.weak.mp
    (Seq.pair (a.weak.mp d.first) (b.weak.mp d.second))
  have k := Seq.gen 22 (Seq.gen 23 u.intro (LTF.U1.Junk.clearSlots (by decide))) (LTF.U1.Junk.clearSlots (by decide))
  exact (Seq.gen 20 (Seq.gen 21 k (LTF.U1.Junk.clearSlots (by decide))) (LTF.U1.Junk.clearSlots (by decide))).intro.proof

def order : Rule (conj basis representative) monotone := by
  let p := conj basis representative
  have h : Seq [p] p := Seq.top
  have t := (Seq.mp.liftTree getCarrier).mp h.first
  have a := (Seq.mp.liftTree contained).mp t.first.first.first.first
  have m := (Seq.mp.liftTree MapCells.membership).mp (Seq.pair t.first.second h.second.first)
  exact ((Seq.mp.liftTree restrict).mp (Seq.pair a m)).intro.proof

def range := all small (all j (imp (conj (mem small 27) (edge F small j)) (mem j 1)))
def escape := conj (mem 102 27) (conj (edge F 102 103) (neg (mem 103 27)))
def later := conj (mem 102 116) (conj (mem 116 27) (edge F 116 i))
def result := all 102 (all 103 (imp escape (all 116 (all i (imp later (mem 27 i))))))

def frameData := conj (Endpoint.trans 90)
  (conj (LimitPair.down.change 30 90) (conj (LimitPair.linear.change 30 90)
  (conj (mem 27 90) (succAt 90 A))))

def frameOf : Rule carrierData frameData := by
  have h : Seq [carrierData] carrierData := Seq.top
  have l : Seq [carrierData] layered := h.first.first.first.first
  have k := l.second.first.second.second.first
  have a : Seq [carrierData] (Endpoint.trans 90) := Alpha.convert k.first (by decide)
  have b : Seq [carrierData] (LimitPair.down.change 30 90) :=
    Alpha.convert k.second.first (by decide)
  have c : Seq [carrierData] (LimitPair.linear.change 30 90) :=
    Alpha.convert k.second.second (by decide)
  have t : Seq [carrierData] (mem 27 90) := l.first.second.second.second.second.second.second.second.second.first
  exact (Seq.pair a (Seq.pair b (Seq.pair c (Seq.pair t h.second.second.second.first)))).intro.proof

def included : Rule (conj frameData (mem 1 A)) (all 42 (imp (mem 42 1) (mem 42 90))) := by
  let p := conj frameData (mem 1 A)
  let Γ := [mem 42 1,p]
  have h : Seq Γ p := Seq.top.weak
  have z : Seq Γ (mem 42 1) := Seq.top
  have a : Seq Γ (iff (mem 1 A) (imp (neg (mem 1 90)) (eq 1 90))) :=
    h.first.second.second.second.second.inst 1 (by decide)
  have t : Seq Γ (imp (mem 1 90) (all 41 (imp (mem 41 1) (mem 41 90)))) :=
    h.first.first.inst 1 (by decide)
  have e : Seq (neg (mem 42 90)::Γ) (neg (mem 1 90)) := by
    apply Seq.deny _ (Seq.top (p := neg (mem 42 90))).weak
    have v : Seq (mem 1 90::neg (mem 42 90)::Γ) (imp (mem 42 1) (mem 42 90)) :=
      (t.weak.weak.mp Seq.top).inst 42 (by decide)
    exact v.mp z.weak.weak
  have d : Seq Γ (mem 42 90) :=
    Seq.raa (eqMove ((a.first.mp h.second).weak.mp e) z.weak rfl) Seq.top
  exact (Seq.gen 42 d.intro (LTF.U1.Junk.clearSlots (by decide))).intro.proof

private def params := conj (conj frameData (mem 1 A)) (conj monotone range)
private def ctx := [later,escape,params]

private def strict : Seq ctx (mem 103 i) := by
  have h : Seq ctx params := Seq.top.weak.weak
  have a : Seq ctx escape := Seq.top.weak
  have b : Seq ctx later := Seq.top
  have d : Seq ctx (imp (conj (mem 102 27) (mem 116 27))
      (imp (conj (edge F 102 103) (edge F 116 i)) (iff (mem 102 116) (mem 103 i)))) :=
    (((h.second.first.inst 102 (by decide)).inst 116 (by decide)).inst 103
      (by decide)).inst i (by decide)
  have u := (d.mp (Seq.pair a.first b.second.first)).mp (Seq.pair a.second.first b.second.second)
  exact u.first.mp b.first

private def bothIn : Seq ctx (conj (mem 103 90) (mem i 90)) := by
  have h : Seq ctx params := Seq.top.weak.weak
  have a : Seq ctx escape := Seq.top.weak
  have b : Seq ctx later := Seq.top
  have u : Seq ctx (imp (conj (mem 102 27) (edge F 102 103)) (mem 103 1)) :=
    (h.second.second.inst 102 (by decide)).inst 103 (by decide)
  have v : Seq ctx (imp (conj (mem 116 27) (edge F 116 i)) (mem i 1)) :=
    (h.second.second.inst 116 (by decide)).inst i (by decide)
  have c := (Seq.mp.liftTree included).mp h.first
  have d : Seq ctx (imp (mem 103 1) (mem 103 90)) := c.inst 103 (by decide)
  have e : Seq ctx (imp (mem i 1) (mem i 90)) := c.inst i (by decide)
  exact Seq.pair (d.mp (u.mp (Seq.pair a.first a.second.first))) (e.mp (v.mp b.second))

private def reach : Rule params result := by
  have h : Seq ctx params := Seq.top.weak.weak
  have a : Seq ctx escape := Seq.top.weak
  have r := h.first.first.second
  have l : Seq ctx (imp (conj (mem 27 90) (mem 103 90))
      (imp (neg (imp (neg (mem 27 103)) (eq 27 103))) (mem 103 27))) :=
    (r.second.first.inst 27 (by decide)).inst 103 (by decide)
  have m := (l.mp (Seq.pair r.second.second.first bothIn.first))
  have y : Seq ctx (imp (neg (mem 27 103)) (eq 27 103)) :=
    Seq.raa (m.weak.mp Seq.top) a.second.second.weak
  have t : Seq ctx (imp (mem i 90) (Endpoint.trans i)) := r.first.inst i (by decide)
  have u : Seq ctx (imp (mem 103 i) (all 41 (imp (mem 41 103) (mem 41 i)))) :=
    (t.mp bothIn.second).inst 103 (by decide)
  have k : Seq ctx (imp (mem 27 103) (mem 27 i)) := (u.mp strict).inst 27 (by decide)
  have n : Seq (neg (mem 27 i)::ctx) (neg (mem 27 103)) :=
    Seq.deny (k.weak.weak.mp Seq.top) Seq.top.weak
  have z : Seq ctx (mem 27 i) :=
    Seq.raa strict.weak (eqMove (y.weak.mp n) (Seq.top (p := neg (mem 27 i))) rfl)
  have q := Seq.gen 116 (Seq.gen i z.intro (LTF.U1.Junk.clearSlots (by decide))) (LTF.U1.Junk.clearSlots (by decide))
  exact (Seq.gen 102 (Seq.gen 103 q.intro (LTF.U1.Junk.clearSlots (by decide))) (LTF.U1.Junk.clearSlots (by decide))).intro.proof

def cross : Rule (conj basis (conj Height.source (conj representative range))) result := by
  let p := conj basis (conj Height.source (conj representative range))
  have h : Seq [p] p := Seq.top
  have a := (Seq.mp.liftTree frameOf).mp ((Seq.mp.liftTree getCarrier).mp h.first)
  have b := (Seq.mp.liftTree order).mp (Seq.pair h.first h.second.second.first)
  exact ((Seq.mp.liftTree reach).mp (Seq.pair (Seq.pair a h.second.first.first)
    (Seq.pair b h.second.second.second))).intro.proof

end LTF.UG2.Column.Cross
