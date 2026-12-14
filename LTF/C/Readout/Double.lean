import LTF.C.Readout.Iterate

/-!
Pair the initial segment of the common row with the final segment of Q.
Slot 1 is b, slot 14 is r. The first matched pair is (0,b+1). The
last pair is (b,r). The successor rule acts on both coordinates.
These are formulas about fibers, before encoding a graph as a set.
-/
namespace LTF.C.Hilbert.Readout.Double
open Formula
open Descent (edge I)
open Stage (mul g)
open Orbit (Q)
open Iterate (D)
open OrbitCover (le)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def link {Γ : List Formula} {p q r : Formula}
    (f : Seq Γ (iff p r)) (g' : Seq Γ (iff q r)) : Seq Γ (iff p q) :=
  Seq.pair (Seq.intro (g'.second.weak.mp (f.first.weak.mp Seq.top)))
    (Seq.intro (f.second.weak.mp (g'.first.weak.mp Seq.top)))

def natAt (i : Nat) := inductiveAtZero.change 0 i
private def bounds := all 16 (all 8 (imp (mem 16 14) (imp (succAt 16 8) (le 8 14))))
private def input := conj First.ticket (conj Half.output
  (conj LeftGraph.next (conj Orbit.indices bounds)))
private def startCtx := [succAt 1 15,vacuous 4,input]

private def origin : Seq startCtx (D 4 15) := by
  have h : Seq startCtx input := Seq.top.weak.weak
  have s : Seq startCtx (succAt 1 15) := Seq.top
  have a : Seq startCtx (imp (natAt 1) (all 5 (imp (succAt 1 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 1 (by decide)
  have t : Seq startCtx (imp (succAt 1 15) (natAt 15)) :=
    (a.mp h.first.second.second.first).inst 15 (by decide)
  have u : Seq startCtx (imp (mem 1 14) (imp (succAt 1 15) (le 15 14))) :=
    (h.second.second.second.second.inst 1 (by decide)).inst 15 (by decide)
  have z : Seq startCtx (imp (edge Q 1 65) (all 5 (imp (succAt 1 5)
      (all 4 (iff (edge Q 5 4) (mul 65 g 4)))))) :=
    (h.second.second.first.inst 1 (by decide)).inst 65 (by decide)
  have w : Seq startCtx (imp (succAt 1 15)
      (all 4 (iff (edge Q 15 4) (mul 65 g 4)))) :=
    (z.mp h.second.first.first.first).inst 15 (by decide)
  have y : Seq startCtx (iff (edge Q 15 68) (mul 65 g 68)) :=
    (w.mp s).inst 68 (by decide)
  have x := (h.second.first.second.first.spec.mp (Seq.top.weak : Seq startCtx (vacuous 4))).spec
  exact Seq.pair (t.mp s) (Seq.pair ((u.mp h.first.second.first.first.first).mp s)
    (Seq.gen 68 (link y x) (fresh (by decide))))

private def start : Seq [input] Iterate.base := by
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  exact origin.intro

private def ctx := [succAt 15 16,D 4 15,succAt 4 5,mem 4 1,input]

private def strict : Seq ctx (mem 15 14) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have d : Seq ctx (D 4 15) := Seq.top.weak
  have a : Seq ctx (imp (mem 4 1) (neg (Half.value 4 I))) :=
    h.second.first.second.second.second.second.inst 4 (by decide)
  have u : Seq ctx (iff (edge Q 15 I) (Half.value 4 I)) := d.second.second.inst I (by decide)
  have n : Seq ctx (neg (edge Q 15 I)) :=
    Seq.deny (u.first.weak.mp Seq.top) (a.mp Seq.top.weak.weak.weak).weak
  have b : Seq (neg (mem 15 14)::ctx) (neg (edge Q 14 I)) :=
    eqMove (d.second.first.weak.mp Seq.top) n.weak (by decide)
  exact Seq.raa h.first.first.second.first.weak b

private def forwardBounds : Seq ctx (conj (natAt 16) (le 16 14)) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have d : Seq ctx (D 4 15) := Seq.top.weak
  have m : Seq ctx (imp (natAt 15) (all 5 (imp (succAt 15 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 15 (by decide)
  have a : Seq ctx (imp (succAt 15 16) (natAt 16)) :=
    (m.mp d.first).inst 16 (by decide)
  have k : Seq ctx (imp (mem 15 14) (imp (succAt 15 16) (le 16 14))) :=
    (h.second.second.second.second.inst 15 (by decide)).inst 16 (by decide)
  exact Seq.pair (a.mp Seq.top) ((k.mp strict).mp Seq.top)

private def matchCell : Seq (edge Q 15 3::ctx) (iff (edge Q 16 68) (Half.value 5 68)) := by
  let Γ := edge Q 15 3::ctx
  have a : Seq Γ (edge Q 15 3) := Seq.top
  have d : Seq Γ (D 4 15) := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak.weak.weak.weak.weak
  have e : Seq Γ (iff (edge Q 15 3) (Half.value 4 3)) := d.second.second.inst 3 (by decide)
  have q : Seq Γ (all 3 (imp (edge Q 15 3) (all 5 (imp (succAt 15 5)
      (all 4 (iff (edge Q 5 4) (mul 3 g 4))))))) :=
    h.second.second.first.inst 15 (by decide)
  have u : Seq Γ (imp (succAt 15 16) (all 4 (iff (edge Q 16 4) (mul 3 g 4)))) :=
    (q.spec.mp a).inst 16 (by decide)
  have b : Seq Γ (iff (edge Q 16 68) (mul 3 g 68)) := (u.mp Seq.top.weak).inst 68 (by decide)
  have f := h.second.first.second.second.first
  have m : Seq Γ (imp (Half.value 4 3) (all 69 (iff (Half.value 5 69) (mul 3 g 69)))) :=
    ((f.spec.mp Seq.top.weak.weak.weak.weak).spec.mp Seq.top.weak.weak.weak).inst 3 (by decide)
  have v : Seq Γ (iff (Half.value 5 68) (mul 3 g 68)) :=
    (m.mp (e.first.mp a)).inst 68 (by decide)
  exact link b v

private def advance : Seq ctx (D 5 16) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have d : Seq ctx (D 4 15) := Seq.top.weak
  have z : Seq ctx (iff (natAt 15) (ex 3 (edge Q 15 3))) :=
    h.second.second.second.first.inst 15 (by decide)
  apply Seq.pair forwardBounds.first
  apply Seq.pair forwardBounds.second
  apply Seq.gen 68 _ (fresh (by decide))
  exact Seq.obtainEx (z.first.mp d.first) matchCell (fresh (by decide)) (by decide)

private def successor : Seq [input] Iterate.step := by
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 16 _ (fresh (by decide))
  exact advance.intro

def endAt := all 15 (imp (D 1 15) (eq 15 14))
private def stop : Seq [input] endAt := by
  let Γ := [D 1 15,input]
  have d : Seq Γ (D 1 15) := Seq.top
  have h : Seq Γ input := Seq.top.weak
  have f : Seq Γ (iff (edge Q 15 I) (Half.value 1 I)) := d.second.second.inst I (by decide)
  have k := f.second.mp h.second.first.second.second.second.first
  have u : Seq Γ (imp (mem 15 14) (neg (edge Q 15 I))) :=
    h.first.first.second.second.inst 15 (by decide)
  exact Seq.gen 15 (d.second.first.mp (Seq.deny k.weak (u.weak.mp Seq.top))).intro
    (fresh (by decide))

def equations := conj Iterate.base (conj Iterate.step
  (conj Iterate.result (conj endAt (D 1 14))))

private def count : Tree (imp input equations) := by
  have h : Seq [input] input := Seq.top
  have n := h.first.second.second.first
  have b := (((Seq.mp.liftTree Iterate.derive).mp n).mp start).mp successor
  have s := (((Seq.mp.liftTree Iterate.segment).mp n).mp start).mp successor
  have f : Seq [input] (D 1 14) := by
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    have d : Seq [D 1 15,input] (D 1 15) := Seq.top
    exact eqMove (stop.spec.weak.mp d) d (by decide)
  exact (Seq.pair start (Seq.pair successor (Seq.pair s (Seq.pair stop f)))).intro.proof

def derive : Tree (imp Reduction.data (imp First.ticket (imp Half.output equations))) := by
  let Γ := [Half.output,First.ticket,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak.weak
  have t : Seq Γ First.ticket := Seq.top.weak
  have q := (Seq.mp.liftTree LeftGraph.derive).mp h
  have k : Seq Γ (imp (natAt 14) (conj (all 8 (imp (vacuous 8) (le 8 14))) bounds)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 14 (by decide)
  have d : Seq Γ input := Seq.pair t (Seq.pair Seq.top (Seq.pair q.second.second.second
    (Seq.pair h.second.second.second.first.second.first (k.mp t.first.first).second)))
  exact ((Seq.mp.liftTree count).mp d).intro.intro.intro.proof

end LTF.C.Hilbert.Readout.Double
