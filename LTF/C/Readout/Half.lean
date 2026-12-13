import LTF.C.Readout.First
import LTF.C.Readout.Line

/-! A second traversal of the same g-column.

The entry at i of the derived graph is c*Q(i), where Q(i) is the
(i+1)-st positive left power. It starts at c*g, satisfies the g-column
recurrence up to the first common column, and reaches I there for the
first time. Neither an additional graph witness nor numeric addition is
needed for these three assertions.
-/
namespace LTF.C.Hilbert.Readout.Half
open Formula
open Descent (edge I)
open Stage (g mul elt)
open Orbit (Q)
open Column (point common)
open OrbitClosure (hit)
open Kernel (kills)

def value (i x : Nat) := ex 66 (conj (edge Q i 66) (mul 65 66 x))
def start := all 4 (imp (vacuous 4) (all 68 (iff (value 4 68) (mul 65 g 68))))
def next := all 4 (imp (mem 4 1) (all 5 (imp (succAt 4 5)
  (all 68 (imp (value 4 68) (all 69 (iff (value 5 69) (mul 68 g 69))))))))
def limit := conj (value 1 I) (all 2 (imp (mem 2 1) (neg (value 2 I))))
def marked := conj (edge Q 1 65) (conj (point 65) (common 65))
def output := conj marked (conj start (conj next limit))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def input := conj Reduction.data (conj First.ticket marked)

private def initial : Tree (imp Reduction.data start) := by
  let Γ := [vacuous 4,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have z := h.second.second.second.first.first.second.second.spec.mp
    (Seq.top : Seq Γ (vacuous 4))
  have e : Seq Γ (imp (edge Q 4 66) (eq 66 g)) := z.second.first.inst 66 (by decide)
  have a : Seq (value 4 68::Γ) (mul 65 g 68) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let v := conj (edge Q 4 66) (mul 65 66 68)
    have p : Seq (v::value 4 68::Γ) v := Seq.top
    exact eqMove (e.weak.weak.mp p.first) p.second (by decide)
  have b : Seq (mul 65 g 68::Γ) (value 4 68) := by
    apply Seq.deny (Seq.pair z.first.weak (Seq.top : Seq (mul 65 g 68::Γ) (mul 65 g 68))).weak
    let t := all 66 (neg (conj (edge Q 4 66) (mul 65 66 68)))
    exact (Seq.top : Seq (t::mul 65 g 68::Γ) t).inst g (by decide)
  have m := Seq.gen 68 (Seq.pair a.intro b.intro) (fresh (by decide))
  exact (Seq.gen 4 m.intro (fresh (by decide))).intro.proof

private def finish : Seq [input] (value 1 I) := by
  have d : Seq [input] input := Seq.top
  have a := d.second.second
  have u : Seq [input] (imp (hit 65) (imp (neg (eq 65 I)) (kills 65 65))) :=
    a.second.second.inst 65 (by decide)
  have y := (u.mp a.second.first.first).mp a.second.first.second.second
  apply Seq.deny (Seq.pair a.first y).weak
  let t := all 66 (neg (conj (edge Q 1 66) (mul 65 66 I)))
  exact (Seq.top : Seq [t,input] t).inst 65 (by decide)

private def early := [conj (edge Q 2 66) (kills 65 66),mem 2 1,input]

private def earlier : Seq early (First.indexed 2) := by
  have h : Seq early input := Seq.top.weak.weak
  have v : Seq early (conj (edge Q 2 66) (kills 65 66)) := Seq.top
  have a := h.second.second.second
  have u := (((Seq.mp.liftTree Line.kernel).mp h.first).spec.mp a.first).mp a.second
  have w : Seq early (hit 66) := by
    apply Seq.deny v.first.weak
    let t := all 13 (neg (edge Q 13 66))
    exact (Seq.top : Seq (t::early) t).inst 2 (by decide)
  have r : Seq early (common 66) := (u.spec.mp w).first.mp v.second
  apply Seq.deny (Seq.pair v.first r).weak
  let t := all 65 (neg (conj (edge Q 2 65) (common 65)))
  exact (Seq.top : Seq (t::early) t).inst 66 (by decide)

private def firstHit : Tree (imp input limit) := by
  have h : Seq [input] input := Seq.top
  have d : Seq [input] limit := by
    apply Seq.pair finish
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    have n : Seq [mem 2 1,input] (neg (First.indexed 2)) :=
      h.second.first.second.first.second.spec.weak.mp Seq.top
    apply Seq.deny _ n.weak
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact earlier.intro.weak.weak.mp Seq.top
  exact d.intro.proof

private def old := conj (edge Q 4 66) (mul 65 66 68)
private def ctx := [old,succAt 4 5,mem 4 1,input]

private def prior : Seq ctx (conj (hit 66) (conj (elt 66) (conj (elt 68) (neg (eq 68 I))))) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have p : Seq ctx old := Seq.top
  have b : Seq ctx (hit 66) := by
    apply Seq.deny p.first.weak
    let t := all 13 (neg (edge Q 13 66))
    exact (Seq.top : Seq (t::ctx) t).inst 4 (by decide)
  have u : Seq ctx (imp (hit 66) (elt 66)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp h.first).inst 66 (by decide)
  have e : Seq ctx (imp (conj (elt 65) (elt 66)) (all 49 (imp (mul 65 66 49) (elt 49)))) :=
    (((Seq.mp.liftTree Distribution.outputs).mp h.first.second.first.second.first).second.inst 65
      (by decide)).inst 66 (by decide)
  have c := h.second.second.second.first.second.first
  have x : Seq ctx (imp (mul 65 66 68) (elt 68)) :=
    (e.mp (Seq.pair c (u.mp b))).inst 68 (by decide)
  have n : Seq ctx (imp (mem 4 1) (neg (value 4 I))) :=
    ((Seq.mp.liftTree firstHit).mp h).second.inst 4 (by decide)
  apply Seq.pair b
  apply Seq.pair (u.mp b)
  apply Seq.pair (x.mp p.second)
  apply Seq.deny _ (n.mp (Seq.top.weak.weak : Seq ctx (mem 4 1))).weak
  apply Seq.witness 66
  exact eqMove (Seq.top : Seq (eq 68 I::ctx) (eq 68 I)) p.weak (by decide)

private def recurrence : Seq ctx (all 67 (iff (edge Q 5 67) (mul 66 g 67))) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have t := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.second.second
  have r : Seq ctx (imp (edge Q 4 66)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul 66 g 4)))))) :=
    (t.inst 4 (by decide)).inst 66 (by decide)
  have k : Seq ctx (iff (edge Q 5 67) (mul 66 g 67)) :=
    ((r.mp Seq.top.first).spec.mp Seq.top.weak).inst 67 (by decide)
  exact Seq.gen 67 k (fresh (by decide))

private def item := conj (edge Q 5 67) (mul 65 67 69)
private def changeName : Tree (imp (value 5 69) (ex 67 item)) := by
  have a : Seq [value 5 69] (value 5 69) := Seq.top
  have r : Seq [value 5 69] (ex 67 item) := by
    apply Seq.deny _ a.weak
    have n : Seq [all 67 (neg item),value 5 69] (all 67 (neg item)) := Seq.top
    exact Seq.gen 66 (n.inst 66 (by decide)) (fresh (by decide))
  exact r.intro.proof

private def forward : Seq ctx (all 69 (imp (value 5 69) (mul 68 g 69))) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have a := h.second.second.second
  have z := (((Seq.mp.liftTree Line.step).mp h.first).spec.mp a.first).mp a.second
  have t : Seq ctx (imp (value 5 69) (ex 67 item)) := Seq.mp.liftTree changeName
  have c : Seq (item::ctx) item := Seq.top
  have p : Seq ctx old := Seq.top
  have w : Seq (item::ctx) (Line.cellStep 65 66 67 68 69) :=
    Seq.pair prior.first.weak (Seq.pair (recurrence.spec.first.weak.mp c.first)
      (Seq.pair p.second.weak (Seq.pair prior.second.second.second.weak c.second)))
  have r : Seq ctx (imp (ex 67 item) (mul 68 g 69)) := by
    apply Seq.intro
    exact Seq.obtainEx Seq.top (z.spec.spec.spec.spec.weak.weak.mp (w.intro.weak.weak.mp Seq.top))
      (fresh (by decide)) (by decide)
  exact Seq.gen 69 (Seq.intro (r.weak.mp (t.weak.mp Seq.top))) (fresh (by decide))

private def image : Seq ctx (ex 43 (value 5 43)) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have t := h.first.second.first.second.first
  have p : Seq ctx (imp (conj (elt 66) (elt g)) (ex 48 (mul 66 g 48))) :=
    (((Seq.mp.liftTree Distribution.outputs).mp t).first.inst 66 (by decide)).inst g (by decide)
  have b : Seq ctx (iff (edge Q 5 48) (mul 66 g 48)) := recurrence.inst 48 (by decide)
  have r := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.first
  have v : Seq ctx (imp (edge Q 5 48) (elt 48)) :=
    (r.inst 5 (by decide)).inst 48 (by decide)
  let prod := conj (elt 43)
    (conj (mul 65 48 43) (all 44 (imp (mul 65 48 44) (eq 43 44))))
  have u : Seq ctx (imp (conj (elt 65) (elt 48)) (ex 43 prod)) :=
    (t.inst 65 (by decide)).inst 48 (by decide)
  apply Seq.obtainEx (p.mp (Seq.pair prior.second.first h.first.second.first.first.second))
    _ (fresh (by decide)) (by decide)
  let Γ := mul 66 g 48::ctx
  have a : Seq Γ (edge Q 5 48) := b.second.weak.mp Seq.top
  have x := h.second.second.second.first.second.first
  apply Seq.obtainEx (u.weak.mp (Seq.pair x.weak (v.weak.mp a))) _ (fresh (by decide)) (by decide)
  have m : Seq (prod::Γ) prod := Seq.top
  apply Seq.witness 43
  apply Seq.deny (Seq.pair a.weak m.second.first).weak
  let k := all 66 (neg (conj (edge Q 5 66) (mul 65 66 43)))
  exact (Seq.top : Seq (k::prod::Γ) k).inst 48 (by decide)

private def reverse : Seq ctx (imp (mul 68 g 69) (value 5 69)) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak
  have d := (Seq.mp.liftTree Kernel.functional).mp h.first.second.first.second.first
  have t : Seq ctx (imp (conj (elt 68) (elt g)) (all 45 (all 46
      (imp (mul 68 g 45) (imp (mul 68 g 46) (eq 45 46)))))) :=
    (d.inst 68 (by decide)).inst g (by decide)
  have y := t.mp (Seq.pair prior.second.second.first h.first.second.first.first.second)
  have u : Seq ctx (imp (mul 68 g 43) (imp (mul 68 g 69) (eq 43 69))) :=
    (y.inst 43 (by decide)).inst 69 (by decide)
  have f : Seq ctx (imp (value 5 43) (mul 68 g 43)) := forward.inst 43 (by decide)
  apply Seq.intro
  apply Seq.obtainEx image.weak _ (fresh (by decide)) (by decide)
  let Γ := value 5 43::mul 68 g 69::ctx
  have a : Seq Γ (value 5 43) := Seq.top
  exact eqMove ((u.weak.weak.mp (f.weak.weak.mp a)).mp Seq.top.weak) a (by decide)

private def traversal : Tree (imp input next) := by
  have both : Seq ctx (all 69 (iff (value 5 69) (mul 68 g 69))) :=
    Seq.gen 69 (Seq.pair forward.spec reverse) (fresh (by decide))
  have t : Seq [input] next := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 68 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.obtainEx Seq.top (both.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact t.intro.proof

private def chosen := conj (edge Q 1 65) (common 65)
private def chosenCtx := [chosen,First.ticket,Reduction.data]

private def select : Seq chosenCtx marked := by
  have c : Seq chosenCtx chosen := Seq.top
  have t : Seq chosenCtx First.ticket := Seq.top.weak
  have h : Seq chosenCtx Reduction.data := Seq.top.weak.weak
  have a : Seq chosenCtx (hit 65) := by
    apply Seq.deny c.first.weak
    let p := all 13 (neg (edge Q 13 65))
    exact (Seq.top : Seq (p::chosenCtx) p).inst 1 (by decide)
  have b : Seq chosenCtx (imp (hit 65) (elt 65)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp h).inst 65 (by decide)
  have n : Seq chosenCtx (neg (eq 65 I)) := by
    apply Seq.deny _ t.second.second.second.weak
    exact eqMove (Seq.top : Seq (eq 65 I::chosenCtx) (eq 65 I)) c.first.weak (by decide)
  exact Seq.pair c.first (Seq.pair (Seq.pair a (Seq.pair (b.mp a) n)) c.second)

def derive : Tree (imp Reduction.data (imp First.ticket (ex 65 output))) := by
  have h : Seq chosenCtx Reduction.data := Seq.top.weak.weak
  have t : Seq chosenCtx input := Seq.pair h (Seq.pair Seq.top.weak select)
  have d : Seq chosenCtx output := Seq.pair select
    (Seq.pair ((Seq.mp.liftTree initial).mp h)
      (Seq.pair ((Seq.mp.liftTree traversal).mp t) ((Seq.mp.liftTree firstHit).mp t)))
  have m : Seq [First.ticket,Reduction.data] First.ticket := Seq.top
  exact (Seq.obtainEx m.second.first.first.second (Seq.witness 65 d)
    (fresh (by decide)) (by decide)).intro.intro.proof

end LTF.C.Hilbert.Readout.Half
