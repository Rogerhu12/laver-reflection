/- Adapted for the G14 column construction from LTF/UG3/ReadGraph.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Projection
import LTF.UG2.Column.Piece

/-! On the clean source graph the membership-only projection test
has exactly the prescribed ordered entries. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Height (D)
open Ordered (op)
open Descent (edge)
set_option maxRecDepth 8192

private def back {Γ : List Formula} {p : Formula} {i j : Nat}
    (e : Seq Γ (eq i j)) (u : Seq Γ (p.change i j)) (h : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) h)).mp e)).mp u

def prepared := conj (transitive D) (conj (mem 66 D) (Height.clean 66))
private def info (x y : Nat) := conj (mem x D) (conj (mem y D) (edge 66 x y))

private def inside : Rule prepared (imp (mem 83 66) (mem 83 D)) := by
  have h : Seq [prepared] prepared := Seq.top
  have a : Seq [prepared] (imp (mem 66 D) (all 2 (imp (mem 2 66) (mem 2 D)))) :=
    h.first.inst 66 (by decide)
  exact ((a.mp h.second.first).inst 83 (by decide)).intro.proof

private def known (x y : Nat) := conj (coordinates D 83 x y)
  (all 41 (all 42 (imp (coordinates D 83 41 42) (conj (eq 41 x) (eq 42 y)))))

private def inspect : Rule prepared (all 64 (all 65
    (imp (Lift.item 83 66 64 65) (known 64 65)))) := by
  let Γ := [Lift.item 83 66 64 65,prepared]
  have h : Seq Γ prepared := Seq.top.weak
  have a : Seq Γ (Lift.item 83 66 64 65) := Seq.top
  have b := ((Seq.mp.liftTree inside).mp h).mp a.first
  have x : Seq Γ (imp (Lift.ordered 83 64 65) (op 83 64 65)) :=
    (((Seq.mp.liftTree (.generalize 34 (.generalize 37 (.generalize 38
      Square.orderedToOp)))).inst 83 (by decide)).inst 64 (by decide)).inst 65 (by decide)
  have m : Seq Γ (imp (conj (op 83 64 65) (conj (transitive D) (mem 83 D))) (known 64 65)) :=
    ((((Seq.mp.liftTree projections).inst 83 (by decide)).inst 64 (by decide)).inst 65
      (by decide)).inst D (by decide)
  have v := m.mp (Seq.pair (x.mp a.second) (Seq.pair h.first b))
  exact (Seq.gen 64 (Seq.gen 65 v.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def forward : Rule prepared (all 64 (all 65 (imp (edge 66 64 65) (reads D 66 64 65)))) := by
  let Γ := [edge 66 64 65,prepared]
  have h : Seq Γ prepared := Seq.top.weak
  have a : Seq Γ (edge 66 64 65) := Seq.top
  have x : Seq Γ (ex 83 (Lift.item 83 66 64 65)) := Alpha.convert a (by decide)
  have v : Seq Γ (reads D 66 64 65) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    have e : Seq (Lift.item 83 66 64 65::Γ) (Lift.item 83 66 64 65) := Seq.top
    have b := ((Seq.mp.liftTree inside).mp h.weak).mp e.first
    have c := ((Seq.mp.liftTree inspect).mp h.weak).spec.spec.mp e
    exact pack 83 b (Seq.pair e.first c.first)
  exact (Seq.gen 64 (Seq.gen 65 v.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def witness := conj (mem 83 66) (coordinates D 83 64 65)
private def pair := conj (Height.inSquare D) (Height.pairAt 83)
private def identify : Rule prepared (imp witness (imp pair (info 64 65))) := by
  let Γ := [pair,witness,prepared]
  have h : Seq Γ prepared := Seq.top.weak.weak
  have a : Seq Γ witness := Seq.top.weak
  have p : Seq Γ pair := Seq.top
  have e : Seq Γ (Lift.item 83 66 15 16) := Seq.pair a.first p.second
  have d : Seq Γ (imp (Lift.item 83 66 15 16) (known 15 16)) :=
    (((Seq.mp.liftTree inspect).mp h).inst 15 (by decide)).inst 16 (by decide)
  have c : Seq Γ (imp (coordinates D 83 64 65) (conj (eq 64 15) (eq 65 16))) :=
    ((d.mp e).second.inst 64 (by decide)).inst 65 (by decide)
  have m : Seq Γ (edge 66 15 16) := Alpha.convert (Seq.witness 83 e) (by decide)
  have y : Seq Γ (info 15 16) := Seq.pair p.first.first (Seq.pair p.first.second m)
  have z := c.mp a.second
  have u : Seq Γ (info 15 65) := back z.second y (by decide)
  have v : Seq Γ (info 64 65) := back z.first u (by decide)
  exact v.intro.intro.intro.proof

def reverse : Rule prepared (all 64 (all 65 (imp (reads D 66 64 65)
    (conj (mem 64 D) (conj (mem 65 D) (edge 66 64 65)))))) := by
  let Γ := [reads D 66 64 65,prepared]
  have h : Seq Γ prepared := Seq.top.weak
  have r : Seq Γ (reads D 66 64 65) := Seq.top
  have v : Seq Γ (info 64 65) := by
    apply Seq.obtainEx (unpack r (fresh (by decide))) _ (fresh (by decide)) (by decide)
    let Δ := conj (mem 83 D) witness::Γ
    have a : Seq Δ (conj (mem 83 D) witness) := Seq.top
    have x : Seq Δ (imp (mem 83 66) (ex 15 (ex 16 pair))) :=
      h.second.second.weak.inst 83 (by decide)
    apply Seq.obtainEx (x.mp a.second.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree identify).mp h.weak.weak.weak).mp a.second.weak.weak).mp Seq.top
  exact (Seq.gen 64 (Seq.gen 65 v.intro (fresh (by decide))) (fresh (by decide))).intro.proof

end LTF.UG2.Column.Projection
