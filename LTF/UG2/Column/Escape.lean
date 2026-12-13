/- Adapted for the G14 column construction from LTF/UG3/Escape.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Cross

/-! The escape condition is imposed on a map agreeing with the representative
    on D. Both the failure of fixation and the escaping edge transfer along
    that agreement, since every ordinal below gamma belongs to D. -/
namespace LTF.UG2.Column.Cross
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (F D i pool)
open Descent (edge)
set_option maxRecDepth 8192

private def moves (f : Nat) := conj (mem 101 27) (neg (edge f 101 101))
private def leaves (f : Nat) := conj (mem 102 27)
  (conj (edge f 102 103) (neg (mem 103 27)))
def moved := ex 101 (moves F)
def outside := ex 102 (ex 103 escape)
def threshold := ex 102 (conj (mem 102 27) (all 116 (all i (imp later (mem 27 i)))))

private def read := conj indices (agrees F 108)

private def toMap : Rule read (imp moved (ex 101 (moves 108))) := by
  let Γ := [moves F,moved,read]
  have t : Seq Γ read := Seq.top.weak.weak
  have x : Seq Γ (moves F) := Seq.top
  have u : Seq Γ (imp (mem 101 27) (mem 101 D)) := t.first.inst 101 (by decide)
  have a : Seq Γ (imp (mem 101 D) (all 105 (iff (edge F 101 105) (edge 108 101 105)))) :=
    t.second.inst 101 (by decide)
  have v : Seq Γ (iff (edge F 101 101) (edge 108 101 101)) :=
    (a.mp (u.mp x.first)).inst 101 (by decide)
  have y := Seq.witness 101 (Seq.pair x.first (Seq.deny (v.second.weak.mp Seq.top) x.second.weak))
  have z : Seq [moved,read] (ex 101 (moves 108)) :=
    Seq.obtainEx Seq.top y (LTF.U1.Junk.clearSlots (by decide)) (by decide)
  exact z.intro.intro.proof

private def fromMap : Rule read (imp (leaves 108) escape) := by
  let Γ := [leaves 108,read]
  have t : Seq Γ read := Seq.top.weak
  have x : Seq Γ (leaves 108) := Seq.top
  have u : Seq Γ (imp (mem 102 27) (mem 102 D)) := t.first.inst 102 (by decide)
  have a : Seq Γ (imp (mem 102 D) (all 105 (iff (edge F 102 105) (edge 108 102 105)))) :=
    t.second.inst 102 (by decide)
  have v : Seq Γ (iff (edge F 102 103) (edge 108 102 103)) :=
    (a.mp (u.mp x.first)).inst 103 (by decide)
  exact (Seq.pair x.first (Seq.pair (v.second.mp x.second.first) x.second.second)).intro.intro.proof

private def against : Rule (conj read (escapes 108)) (imp moved outside) := by
  let p := conj read (escapes 108)
  let Γ := [moved,p]
  have h : Seq Γ p := Seq.top.weak
  have c : Seq Γ (imp (imp (neg (mem 27 27)) (eq 27 27))
      (imp (ex 101 (moves 108)) (ex 102 (ex 103 (leaves 108))))) :=
    h.second.inst 27 (by decide)
  have d := ((Seq.mp.liftTree toMap).mp h.first).mp (Seq.top (p := moved))
  have e := (c.mp (Seq.intro (Seq.ax (.refl 27)))).mp d
  have z : Seq Γ outside := by
    apply Seq.obtainEx e _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    exact Seq.witness 102 (Seq.witness 103
      (((Seq.mp.liftTree fromMap).mp h.first.weak.weak).mp Seq.top))
  exact z.intro.intro.proof

private def resident := conj (valid 108 106) (conj (agrees F 108)
  (conj (edge F 27 106) (all 109 (imp (edge F 27 109) (eq 109 106)))))

private def dropNames : Rule indices (imp (eligible F) (imp moved outside)) := by
  have t : Seq [resident,indices] resident := Seq.top
  have k : Seq [resident,indices] (escapes 108) := t.first.second.second.second.second
  have d := (Seq.mp.liftTree against).mp (Seq.pair (Seq.pair Seq.top.weak t.second.first) k)
  exact (Height.unpack [106,107,108] d (by decide)).intro.intro.proof

def escapeIf : Rule (conj basis representative) (imp moved outside) := by
  let p := conj basis representative
  have h : Seq [p] p := Seq.top
  have c := (Seq.mp.liftTree getCarrier).mp h.first
  have a := (Seq.mp.liftTree contained).mp c.first.first.first.first
  have t : Seq [p] (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    c.first.second.inst F (by decide)
  exact (((Seq.mp.liftTree dropNames).mp a).mp (t.first.mp h.second.first).second).intro.proof

private def collect : Rule result (imp outside threshold) := by
  let Γ := [outside,result]
  have h : Seq Γ result := Seq.top.weak
  have v : Seq Γ threshold := by
    apply Seq.obtainEx (Seq.top (p := outside)) _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    have u : Seq (escape::ex 103 escape::Γ) escape := Seq.top
    exact Seq.witness 102 (Seq.pair u.first (h.spec.spec.weak.weak.mp u))
  exact v.intro.intro.proof

def eventual : Rule (conj basis (conj Height.source (conj representative range)))
    (imp moved threshold) := by
  let p := conj basis (conj Height.source (conj representative range))
  have h : Seq [p] p := Seq.top
  have c := (Seq.mp.liftTree collect).mp ((Seq.mp.liftTree cross).mp h)
  have m := (Seq.mp.liftTree escapeIf).mp (Seq.pair h.first h.second.second.first)
  exact (c.weak.mp (m.weak.mp (Seq.top (p := moved)))).intro.intro.proof

end LTF.UG2.Column.Cross
