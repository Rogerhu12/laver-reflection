/- Adapted for the G14 column construction from LTF/UG3/Projection.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Relative

/-! A test of the two coordinates of a Kuratowski pair with only
membership, connectives and quantifiers over the rank model. The
first coordinate is in every member, the second in some member.
If the second is common, every element of every member is common.
This includes coincident coordinates. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Restriction (unordered)
open Ordered (op)
set_option maxRecDepth 8192

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def within (r i : Nat) (p : Formula) := neg (all i (imp (mem i r) (neg p)))
def common (r w x : Nat) := all 84 (imp (mem 84 r) (imp (mem 84 w) (mem x 84)))
def someIn (r w x : Nat) := within r 84 (conj (mem 84 w) (mem x 84))
def uniform (r w : Nat) := all 85 (imp (mem 85 r) (imp (mem 85 w)
  (all 86 (imp (mem 86 r) (imp (mem 86 85) (common r w 86))))))
def coordinates (r w x y : Nat) := conj (common r w x)
  (conj (someIn r w y) (imp (common r w y) (uniform r w)))
def reads (r g x y : Nat) := within r 83 (conj (mem 83 g) (coordinates r 83 x y))

variable {Γ : List Formula} {p q r : Formula} {i d : Nat}
def pack (i : Nat) (a : Seq Γ (mem i d)) (b : Seq Γ p) : Seq Γ (within d i p) :=
  Seq.deny b.weak (Seq.top.spec.mp a.weak)

def unpack (h : Seq Γ (within d i p)) (f : Fresh i Γ) : Seq Γ (ex i (conj (mem i d) p)) := by
  let a := all i (neg (conj (mem i d) p))
  have b : Seq (p::mem i d::a::Γ) a := Seq.top.weak.weak
  have z : Seq (mem i d::a::Γ) (neg p) := Seq.deny (Seq.pair Seq.top.weak Seq.top) b.spec
  exact Seq.deny (Seq.gen i z.intro (f.cons (by simp [a,occurs]))) h.weak

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def shape := conj (unordered 17 31 31 19)
  (conj (unordered 18 31 32 19) (unordered 30 17 18 19))
private def base := conj shape (conj (transitive 3) (mem 30 3))

private def leftMem : Seq [base] (mem 17 30) := by
  have h : Seq [base] base := Seq.top
  have a : Seq [base] (iff (mem 17 30) (imp (neg (eq 17 17)) (eq 17 18))) :=
    h.first.second.second.inst 17 (by decide)
  exact a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 17)) Seq.top))

private def rightMem : Seq [base] (mem 18 30) := by
  have h : Seq [base] base := Seq.top
  have a : Seq [base] (iff (mem 18 30) (imp (neg (eq 18 17)) (eq 18 18))) :=
    h.first.second.second.inst 18 (by decide)
  exact a.second.mp (Seq.intro (Seq.ax (.refl 18)))

private def inner : Seq [base] (conj (mem 17 3) (mem 18 3)) := by
  have h : Seq [base] base := Seq.top
  have a : Seq [base] (imp (mem 30 3) (all 2 (imp (mem 2 30) (mem 2 3)))) :=
    h.second.first.inst 30 (by decide)
  have x : Seq [base] (imp (mem 17 30) (mem 17 3)) := (a.mp h.second.second).inst 17 (by decide)
  have y : Seq [base] (imp (mem 18 30) (mem 18 3)) := (a.mp h.second.second).inst 18 (by decide)
  exact Seq.pair (x.mp leftMem) (y.mp rightMem)

private def firstValue : Seq [base] (common 3 30 31) := by
  let Γ := [mem 84 30,mem 84 3,base]
  have h : Seq Γ base := Seq.top.weak.weak
  have a : Seq Γ (iff (mem 84 30) (imp (neg (eq 84 17)) (eq 84 18))) :=
    h.first.second.second.inst 84 (by decide)
  have l : Seq Γ (iff (mem 31 17) (imp (neg (eq 31 31)) (eq 31 31))) :=
    h.first.first.inst 31 (by decide)
  have e : Seq Γ (iff (mem 31 18) (imp (neg (eq 31 31)) (eq 31 32))) :=
    h.first.second.first.inst 31 (by decide)
  have x := l.second.mp (Seq.intro (Seq.ax (.refl 31)))
  have y := e.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 31)) Seq.top))
  have z : Seq Γ (mem 31 84) := by
    apply Seq.raa x.weak
    have n : Seq (neg (mem 31 84)::Γ) (neg (eq 84 17)) :=
      Seq.deny x.weak.weak (eqMove (Seq.top (p := eq 84 17)) (Seq.top (p := neg (mem 31 84))).weak rfl)
    have t := (a.first.mp Seq.top).weak.mp n
    exact Seq.boom y.weak (eqMove t (Seq.top (p := neg (mem 31 84))) rfl)
  exact Seq.gen 84 z.intro.intro (fresh (by decide))

private def firstOnly : Seq [base] (all 41 (imp (common 3 30 41) (eq 41 31))) := by
  let Γ := [common 3 30 41,base]
  have h : Seq Γ base := Seq.top.weak
  have c : Seq Γ (common 3 30 41) := Seq.top
  have a : Seq Γ (imp (mem 17 3) (imp (mem 17 30) (mem 41 17))) := c.inst 17 (by decide)
  have l : Seq Γ (iff (mem 41 17) (imp (neg (eq 41 31)) (eq 41 31))) :=
    h.first.first.inst 41 (by decide)
  have e := l.first.mp ((a.mp inner.first.weak).mp leftMem.weak)
  have b : Seq Γ (eq 41 31) := Seq.raa (e.weak.mp Seq.top) Seq.top
  exact Seq.gen 41 b.intro (fresh (by decide))

private def secondValue : Seq [base] (mem 32 18) := by
  have h : Seq [base] base := Seq.top
  have f : Seq [base] (iff (mem 32 18) (imp (neg (eq 32 31)) (eq 32 32))) :=
    h.first.second.first.inst 32 (by decide)
  exact f.second.mp (Seq.intro (Seq.ax (.refl 32)))

private def present : Seq [base] (someIn 3 30 32) := by
  let n := all 84 (imp (mem 84 3) (neg (conj (mem 84 30) (mem 32 84))))
  have k : Seq [n,base] n := Seq.top
  have m : Seq [n,base] (imp (mem 18 3) (neg (conj (mem 18 30) (mem 32 18)))) :=
    k.inst 18 (by decide)
  exact Seq.deny (Seq.pair rightMem secondValue).weak (m.mp inner.second.weak)

private def alternative : Seq [base] (all 85 (all 86 (imp (mem 85 30)
    (imp (mem 86 85) (imp (neg (eq 86 31)) (eq 86 32)))))) := by
  let Γ := [neg (eq 86 31),mem 86 85,mem 85 30,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak
  have n : Seq Γ (neg (eq 86 31)) := Seq.top
  have d : Seq Γ (mem 86 85) := Seq.top.weak
  have a : Seq Γ (iff (mem 85 30) (imp (neg (eq 85 17)) (eq 85 18))) :=
    h.first.second.second.inst 85 (by decide)
  have l : Seq Γ (iff (mem 86 17) (imp (neg (eq 86 31)) (eq 86 31))) :=
    h.first.first.inst 86 (by decide)
  have e : Seq Γ (iff (mem 86 18) (imp (neg (eq 86 31)) (eq 86 32))) :=
    h.first.second.first.inst 86 (by decide)
  have b : Seq Γ (neg (eq 85 17)) :=
    Seq.deny ((l.first.weak.mp (eqMove (Seq.top (p := eq 85 17)) d.weak rfl)).mp n.weak) n.weak
  have c := (a.first.mp Seq.top.weak.weak).mp b
  have g := (e.first.mp (eqMove c d rfl)).mp n
  exact Seq.gen 85 (Seq.gen 86 g.intro.intro.intro (fresh (by decide))) (fresh (by decide))

private def correct : Seq [base] (coordinates 3 30 31 32) := by
  let Γ := [mem 86 85,mem 86 3,mem 85 30,mem 85 3,common 3 30 32,base]
  have h : Seq Γ (common 3 30 32) := Seq.top.weak.weak.weak.weak
  have a : Seq Γ (imp (neg (eq 86 31)) (eq 86 32)) :=
    (alternative.spec.spec.weak.weak.weak.weak.weak.mp Seq.top.weak.weak).mp Seq.top
  have c : Seq Γ (common 3 30 31) := firstValue.weak.weak.weak.weak.weak
  have v : Seq Γ (common 3 30 86) := by
    let n := neg (common 3 30 86)
    have t : Seq (n::Γ) n := Seq.top
    have y : Seq (n::Γ) (neg (eq 86 31)) :=
      Seq.deny c.weak.weak (eqMove (Seq.top (p := eq 86 31)) t.weak (by decide))
    exact Seq.raa h.weak (eqMove (a.weak.mp y) t (by decide))
  have q := Seq.gen 86 v.intro.intro (fresh (by decide))
  have z := Seq.gen 85 q.intro.intro (fresh (by decide))
  exact Seq.pair firstValue (Seq.pair present z.intro)

private def detected : Seq [base] (all 41 (all 42 (imp (coordinates 3 30 41 42)
    (conj (eq 41 31) (eq 42 32))))) := by
  let p := coordinates 3 30 41 42
  let Γ := [p,base]
  have h : Seq Γ p := Seq.top
  have a := firstOnly.spec.weak.mp h.first
  have y : Seq Γ (imp (neg (eq 42 31)) (eq 42 32)) := by
    apply Seq.obtainEx (unpack h.second.first (fresh (by decide))) _ (fresh (by decide)) (by decide)
    let q := conj (mem 84 3) (conj (mem 84 30) (mem 42 84))
    have m : Seq (q::Γ) q := Seq.top
    have r : Seq [base] (imp (mem 84 30) (imp (mem 42 84)
        (imp (neg (eq 42 31)) (eq 42 32)))) :=
      (alternative.inst 84 (by decide)).inst 42 (by decide)
    exact (r.weak.weak.mp m.second.first).mp m.second.second
  have t : Seq (eq 42 31::Γ) (eq 42 32) := by
    let Δ := eq 42 31::Γ
    have e : Seq Δ (eq 42 31) := Seq.top
    have k : Seq Δ (common 3 30 42) :=
      Seq.raa firstValue.weak.weak.weak (eqMove e.weak (Seq.top (p := neg (common 3 30 42)))
        (by decide))
    have u := h.second.second.weak.mp k
    have d : Seq Δ (imp (mem 18 3) (imp (mem 18 30) (all 86
        (imp (mem 86 3) (imp (mem 86 18) (common 3 30 86)))))) :=
      u.inst 18 (by decide)
    have i : Seq Δ (imp (mem 32 3) (imp (mem 32 18) (common 3 30 32))) :=
      ((d.mp inner.second.weak.weak).mp rightMem.weak.weak).inst 32 (by decide)
    have l : Seq [base] base := Seq.top
    have m : Seq [base] (imp (mem 18 3) (all 2 (imp (mem 2 18) (mem 2 3)))) :=
      l.second.first.inst 18 (by decide)
    have n : Seq [base] (imp (mem 32 18) (mem 32 3)) :=
      (m.mp inner.second).inst 32 (by decide)
    have o := (i.mp (n.mp secondValue).weak.weak).mp secondValue.weak.weak
    have v : Seq [base] (imp (common 3 30 32) (eq 32 31)) := firstOnly.inst 32 (by decide)
    exact Seq.raa e.weak (eqMove (v.weak.weak.mp o).weak (Seq.top (p := neg (eq 42 32))) rfl)
  have z := branch y t Seq.top
  exact Seq.gen 41 (Seq.gen 42 (Seq.pair a z).intro (fresh (by decide))) (fresh (by decide))

private def hypothesis := conj (op 30 31 32) (conj (transitive 3) (mem 30 3))
private def conclusion := conj (coordinates 3 30 31 32)
  (all 41 (all 42 (imp (coordinates 3 30 41 42) (conj (eq 41 31) (eq 42 32)))))

def projections : Tree (all 30 (all 31 (all 32 (all 3 (imp hypothesis conclusion))))) := by
  have h : Seq [hypothesis] hypothesis := Seq.top
  have u : Seq [hypothesis] conclusion := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have a : Seq [shape,ex 18 shape,hypothesis] base := Seq.pair Seq.top h.second.weak.weak
    exact (Seq.mp.liftTree (Seq.pair correct detected).intro.proof).mp a
  exact .generalize 30 (.generalize 31 (.generalize 32 (.generalize 3 u.intro.proof)))

end LTF.UG2.Column.Projection
