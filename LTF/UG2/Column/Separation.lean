/- Adapted for the G14 column construction from LTF/UG3/Separation.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Piece

/-! Build a cut at a specified level. The two coordinates of every
retained Kuratowski pair are recovered by injection, also for the
direction from a successful lookup to membership in the small square. -/
namespace LTF.UG2.Column.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D inSquare pairAt cell)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def accepted (w : Nat) := conj (inSquare D) (conj (inSquare 121) (pairAt w))
private def test (w : Nat) := ex 15 (ex 16 (accepted w))
private def desc := all 0 (iff (mem 0 122) (conj (mem 0 115) (test 0)))

private def separate : Tree (ex 122 desc) := by
  let p := test 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  let q := ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 115) (test 0))))
  have v : Seq [] q := h.inst 115 (by decide)
  exact ((Seq.mp.liftTree (Alpha.sound 56 q (ex 122 desc) (by decide))).mp v).proof

private def clean : Rule desc (Height.clean 122) := by
  let Γ := [mem 0 122,desc]
  have h : Seq Γ desc := Seq.top.weak
  have d := (h.spec.first.mp (Seq.top : Seq Γ (mem 0 122))).second
  have y : Seq Γ Height.cut := by
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have a : Seq (accepted 0::ex 16 (accepted 0)::Γ) (accepted 0) := Seq.top
    exact Seq.witness 15 (Seq.witness 16 (Seq.pair a.first a.second.second))
  exact (Seq.gen 0 y.intro (fresh (by decide))).intro.proof

private def inject : Rule (Lift.ordered 34 37 38)
    (imp (pairAt 34) (conj (eq 37 15) (eq 38 16))) := by
  let Γ := [pairAt 34,Lift.ordered 34 37 38]
  have u : Seq Γ (imp (pairAt 34) (Ordered.op 34 15 16)) :=
    ((Seq.mp.liftTree (.generalize 37 (.generalize 38 orderedToOp))).inst 15
      (by decide)).inst 16 (by decide)
  have d : Seq Γ (imp (Ordered.op 34 37 38)
      (imp (Ordered.op 34 15 16) (conj (eq 37 15) (eq 38 16)))) :=
    (((((Seq.mp.liftTree (.generalize 34 (.generalize 33 (.generalize 32
      (.generalize 31 (.generalize 30 Ordered.inject)))))).inst 16 (by decide)).inst 15
      (by decide)).inst 38 (by decide)).inst 37 (by decide)).inst 34 (by decide)
  have z := (d.mp ((Seq.mp.liftTree orderedToOp).mp Seq.top.weak)).mp (u.mp Seq.top)
  exact z.intro.intro.proof

private def contents := conj (conj (mem 37 D) (mem 38 D))
  (conj (conj (mem 37 121) (mem 38 121)) (Lift.ordered 34 37 38))

private def recover : Rule (test 34) (imp (pairAt 34) (inSquare 121)) := by
  let Γ := [pairAt 34,test 34]
  have t : Seq Γ (ex 37 (ex 38 contents)) :=
    Alpha.convert (Seq.top.weak : Seq Γ (test 34)) (by decide)
  have a : Seq Γ (inSquare 121) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have d : Seq (contents::ex 38 contents::Γ) contents := Seq.top
    have e := ((Seq.mp.liftTree inject).mp d.second.second).mp Seq.top.weak.weak
    exact Seq.pair (eqMove e.first d.second.first.first rfl)
      (eqMove e.second d.second.first.second rfl)
  exact a.intro.intro.proof

private def into : Rule desc (imp (cell 122) (conj (inSquare 121) (cell 115))) := by
  let Γ := [cell 122,desc]
  have h : Seq Γ desc := Seq.top.weak
  have d : Seq Γ (iff (mem 34 122) (conj (mem 34 115) (test 34))) := h.inst 34 (by decide)
  let b := conj (mem 34 122) (pairAt 34)
  have t : Seq Γ (ex 34 b) := Alpha.convert (Seq.top : Seq Γ (cell 122)) (by decide)
  have a : Seq Γ (conj (inSquare 121) (cell 115)) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have k : Seq (b::Γ) b := Seq.top
    have r := d.first.weak.mp k.first
    have e := ((Seq.mp.liftTree recover).mp r.second).mp k.second
    have x : Seq (b::Γ) (ex 34 (conj (mem 34 115) (pairAt 34))) :=
      Seq.witness 34 (Seq.pair r.first k.second)
    exact Seq.pair e (Alpha.convert x (by decide))
  exact a.intro.intro.proof

private def fromSquare : Rule desc (imp (inSquare D)
    (imp (conj (inSquare 121) (cell 115)) (cell 122))) := by
  let a := conj (inSquare 121) (cell 115)
  let Γ := [a,inSquare D,desc]
  have h : Seq Γ desc := Seq.top.weak.weak
  have d : Seq Γ (iff (mem 7 122) (conj (mem 7 115) (test 7))) := h.inst 7 (by decide)
  have b : Seq Γ a := Seq.top
  have z : Seq Γ (cell 122) := by
    apply Seq.obtainEx b.second _ (fresh (by decide)) (by decide)
    let q := conj (mem 7 115) (pairAt 7)
    have v : Seq (q::Γ) q := Seq.top
    have u : Seq (q::Γ) (test 7) :=
      Seq.witness 15 (Seq.witness 16 (Seq.pair Seq.top.weak.weak (Seq.pair b.first.weak v.second)))
    exact Seq.witness 7 (Seq.pair (d.second.weak.mp (Seq.pair v.first u)) v.second)
  exact z.intro.intro.intro.proof

def direct (g t : Nat) := all 15 (all 16
  (imp (cell t) (conj (inSquare 121) (cell g))))

def cutWithDomain : Tree (ex 122 (conj (piece 115 121 122) (direct 115 122))) := by
  have h : Seq [desc] desc := Seq.top
  have a := (Seq.mp.liftTree into).mp h
  have b := (Seq.mp.liftTree fromSquare).mp h
  have v : Seq [desc] (Height.tests D (iff (cell 122) (conj (inSquare 121) (cell 115)))) :=
    Seq.gen 15 (Seq.gen 16 (Seq.intro (Seq.pair a.weak (b.weak.mp Seq.top)))
      (fresh (by decide))) (fresh (by decide))
  have y : Seq [desc] (direct 115 122) :=
    Seq.gen 15 (Seq.gen 16 a (fresh (by decide))) (fresh (by decide))
  have z := Seq.witness 122 (Seq.pair (Seq.pair ((Seq.mp.liftTree clean).mp h) v) y)
  exact (Seq.obtainEx (Seq.mp.liftTree separate) z (fresh (by decide)) (by decide)).proof

def cutAt : Tree (ex 122 (piece 115 121 122)) :=
  (Stage.liftEx 122 LTF.U1.project).mp cutWithDomain

end LTF.UG2.Column.Square
