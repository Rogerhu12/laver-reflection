import LTF.UP1.Shrink

/-! Comparisons of positive return indices. -/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

namespace Order

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def test (i : Nat) := imp (neg (mem 121 i)) (le i 121)
private def interval := OrbitCover.interval 121

private def zero : Rule interval (Induction.base (test 0)) := by
  have h : Seq [interval] interval := Seq.top
  have a : Seq [interval] (imp (vacuous 4) (le 4 121)) := h.first.inst 4 (by decide)
  have b : Seq [interval] (Induction.base (test 0)) := by
    change Seq [interval] (all 4 (imp (vacuous 4) (test 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.intro (a.weak.mp Seq.top).weak
  exact b.intro.proof

private def step : Rule interval (Induction.step (test 0)) := by
  let Γ := [neg (mem 121 5),succAt 4 5,test 4,interval]
  have h : Seq Γ interval := Seq.top.weak.weak.weak
  have i : Seq Γ (test 4) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have n : Seq Γ (neg (mem 121 5)) := Seq.top
  have m : Seq Γ (iff (mem 121 5) (le 121 4)) := s.inst 121 (by decide)
  have w : Seq Γ (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have a := w.second.mp (Seq.ax (.refl 4)).weak.intro
  have j : Seq Γ (neg (mem 121 4)) :=
    Seq.deny (m.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))) n.weak
  have b : Seq Γ (mem 4 121) := by
    apply Seq.raa _ n.weak
    exact eqMove ((i.mp j).weak.mp Seq.top) a.weak (by decide)
  have r : Seq Γ (imp (mem 4 121) (imp (succAt 4 5) (le 5 121))) :=
    (h.second.inst 4 (by decide)).inst 5 (by decide)
  have d : Seq [interval] (Induction.step (test 0)) := by
    change Seq [interval] (all 4 (imp (test 4) (all 5 (imp (succAt 4 5) (test 5)))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    exact ((r.mp b).mp s).intro.intro
  exact d.intro.proof

def linear : Rule (conj (nat 113) (nat 121)) (imp (neg (mem 121 113)) (le 113 121)) := by
  let p := conj (nat 113) (nat 121)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (Statement.inductiveAtZero.change 0 121) interval) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 121 (by decide)
  have w := t.mp (Alpha.convert h.second (by decide))
  have b := (Seq.mp.liftTree zero).mp w
  have k := (Seq.mp.liftTree step).mp w
  have i := Induction.unrestricted (test 0) ⟨by decide,by decide,by decide,by decide⟩
  have v : Seq [p] (imp (Statement.inductiveAtZero.change 0 113) (test 113)) :=
    (((Seq.mp.liftTree i).mp b).mp k).inst 113 (by decide)
  exact (v.mp (Alpha.convert h.first (by decide))).intro.proof

end Order

namespace Shrink

def halfWitness := ex 121 (conj (nat 121) (conj (pos 121)
  (conj (mapped 112 121) (twice 121 111))))
def monotone := imp (conj (nat 113) (conj (nat 121) (conj (le 113 121) (twice 121 111))))
  doubling

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def common := conj (nat 121) (conj (pos 121) (conj (mapped 112 121) (twice 121 111)))
private def reduced := conj (conj current graph) returns

/-- Minimality bounds the new return by any positive column killed in the
image. In particular, it suffices to produce the common column at half length. -/
def before : Rule (conj returns common) (le 113 121) := by
  let p := conj returns common
  have h : Seq [p] p := Seq.top
  have m := h.first.first.first.second
  have u : Seq [p] (imp (mem 121 113) (imp (pos 121) (neg (mapped 112 121)))) :=
    m.second.second.second.inst 121 (by decide)
  have a := (Seq.mp.liftTree Order.linear).mp (Seq.pair m.first h.second.first)
  have n : Seq [p] (neg (mem 121 113)) :=
    Seq.deny h.second.second.second.first.weak ((u.weak.mp Seq.top).mp h.second.second.first.weak)
  exact (a.mp n).intro.proof

def compareAtHalf (half : Rule (conj current graph) halfWitness) (mono : Tree monotone) :
    Tree comparison := by
  have h : Seq [reduced] reduced := Seq.top
  have r : Seq [reduced] doubling := by
    apply Seq.obtainEx ((Seq.mp.liftTree half).mp h.first) _ (fresh (by decide)) (by decide)
    have c : Seq [common,reduced] common := Seq.top
    have b := (Seq.mp.liftTree before).mp (Seq.pair h.second.weak c)
    have a := h.second.first.first.second.first
    exact (Seq.mp.liftTree mono).mp
      (Seq.pair a.weak (Seq.pair c.first (Seq.pair b c.second.second.second)))
  exact Tree.generalize 115 (Tree.generalize 116 (Tree.generalize 110 (Tree.generalize 111
    (Tree.generalize 114 (Tree.generalize 112 (Tree.generalize 113 r.intro.proof))))))

end Shrink
end LTF.UP1
