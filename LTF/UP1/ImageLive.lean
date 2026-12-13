import LTF.UP1.ImageReduction
import LTF.UP1.Row

/-! At a nontrivial first return the image generator cannot be the unit.
Use the internal index one below the given length and retain the two
traversals of this very image. -/
namespace LTF.UP1.ImageLive
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g)
open Orbit (Q)
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def inner := conj (vacuous 157) (mem 157 154)
private def outer := conj (mem 154 111) (pos 154)
private def ctx := [succAt 157 151,inner,outer,nat 111]

private def below : Seq ctx (mem 151 111) := by
  have n : Seq ctx (nat 111) := Seq.top.weak.weak.weak
  have a : Seq ctx outer := Seq.top.weak.weak
  have b : Seq ctx inner := Seq.top.weak
  have h : Seq ctx (inductiveAtZero.change 0 111) := Alpha.convert n (by decide)
  have q : Seq ctx (imp (mem 154 111) (inductiveAtZero.change 0 154)) :=
    (((Seq.mp.liftTree Row.hereditary).inst 111 (by decide)).mp h).inst 154 (by decide)
  have t : Seq ctx (imp (inductiveAtZero.change 0 154) (OrbitCover.interval 154)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 154 (by decide)
  have u : Seq ctx (imp (mem 157 154) (imp (succAt 157 151) (le 151 154))) :=
    ((t.mp (q.mp a.first)).second.inst 157 (by decide)).inst 151 (by decide)
  have v := (u.mp b.second).mp (Seq.top : Seq ctx (succAt 157 151))
  have t' : Seq ctx (imp (inductiveAtZero.change 0 111) (transitive 111)) :=
    (Seq.mp.liftTree Row.ordinal).inst 111 (by decide)
  have w : Seq ctx (imp (mem 151 154) (mem 151 111)) :=
    (((t'.mp h).inst 154 (by decide)).mp a.first).inst 151 (by decide)
  let Δ := neg (mem 151 111)::ctx
  have r : Seq Δ (neg (mem 151 154)) := Seq.deny (w.weak.weak.mp Seq.top) Seq.top.weak
  have e := v.weak.mp r
  have m : Seq Δ (neg (mem 154 111)) :=
    eqMove e (Seq.top : Seq Δ (neg (mem 151 111))) rfl
  exact Seq.raa a.first.weak m

private def one := conj (mem 151 111) (conj (pos 151)
  (ex 157 (conj (vacuous 157) (succAt 157 151))))

private def thereIsOne : Rule (nat 111) (imp (nontrivial 111) (ex 151 one)) := by
  have s : Seq ctx (succAt 157 151) := Seq.top
  have b : Seq ctx inner := Seq.top.weak
  have v : Seq ctx (iff (mem 157 151) (le 157 157)) := s.inst 157 (by decide)
  have p : Seq ctx (pos 151) := Seq.witness 157
    (Seq.pair b.first (v.second.mp (Seq.intro (Seq.ax (.refl 157)))))
  have w : Seq ctx one :=
    Seq.pair below (Seq.pair p (Seq.witness 157 (Seq.pair b.first s)))
  let Γ := [inner,outer,nat 111]
  have e : Seq Γ inner := Seq.top
  have z : Seq Γ (imp (vacuous 157) (inductiveAtZero.change 0 157)) :=
    (Seq.mp.liftTree Induction.natBase).inst 157 (by decide)
  have t : Seq Γ (imp (inductiveAtZero.change 0 157) (ex 5 (succAt 157 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 157 (by decide)
  have f : Seq Γ (ex 151 (succAt 157 151)) :=
    Alpha.convert (t.mp (z.mp e.first)) (by decide)
  have d : Seq Γ (ex 151 one) :=
    Seq.obtainEx f (Seq.witness 151 w) (fresh (by decide)) (by decide)
  have k : Seq [outer,nat 111] outer := Seq.top
  have a : Seq [outer,nat 111] (ex 151 one) :=
    Seq.obtainEx k.second d (fresh (by decide)) (by decide)
  have r : Seq [nontrivial 111,nat 111] (ex 151 one) :=
    Seq.obtainEx Seq.top (a.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact r.intro.intro.proof

private def reaches : Rule (conj Stage.origin one) (left 151 g) := by
  let p := conj Stage.origin one
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (vacuous 157) (conj (edge Q 157 g)
      (conj (all 15 (imp (edge Q 157 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 157 15) (eq 15 g)))))) :=
    h.first.inst 157 (by decide)
  have d : Seq [p] (ex 150 (conj (succAt 150 151) (edge Q 150 g))) := by
    apply Seq.obtainEx h.second.second.second _ (fresh (by decide)) (by decide)
    let c := conj (vacuous 157) (succAt 157 151)
    have w : Seq [c,p] c := Seq.top
    apply Seq.deny (Seq.pair w.second (t.weak.mp w.first).first).weak
    let n := all 150 (neg (conj (succAt 150 151) (edge Q 150 g)))
    have s : Seq [n,c,p] n := Seq.top
    exact s.inst 157 (by decide)
  have r : Seq [p] (left 151 g) := d.weak.intro
  exact r.intro.proof

def input := conj Reduction.data (conj (image 110 111) (nontrivial 111))

def nonunit : Rule input (neg (edge 110 g I)) := by
  have h : Seq [input] input := Seq.top
  have l := h.second.first.second
  have o := h.first.second.second.second.first.first.second.second
  have u := ((Seq.mp.liftTree thereIsOne).mp l.first).mp h.second.second
  have r : Seq [input] (neg (edge 110 g I)) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let Γ := [one,input]
    have a : Seq Γ one := Seq.top
    have k := (Seq.mp.liftTree reaches).mp (Seq.pair o.weak a)
    have m := (l.second.second.second.spec.weak.mp a.first).mp a.second.first
    apply Seq.deny _ m.weak
    have e : Seq (edge 110 g I::Γ) (edge 110 g I) := Seq.top
    apply Seq.deny (Seq.pair k.weak e).weak
    let n := all 152 (neg (conj (left 151 152) (edge 110 152 I)))
    have v : Seq (n::edge 110 g I::Γ) n := Seq.top
    exact v.inst g (by decide)
  exact r.intro.proof

def supply : Rule input (ex 114 ImageReduction.input) := by
  have h : Seq [input] input := Seq.top
  have m := h.second.first.first
  have k := (Seq.mp.liftTree OrbitClosure.generator).mp h.first
  have n := (Seq.mp.liftTree nonunit).mp h
  let c := conj (onOrbit 101) (conj (edge 110 g 101)
    (all 102 (imp (edge 110 g 102) (eq 101 102))))
  have s : Seq [input] (imp (onOrbit g) (ex 101 c)) := m.first.inst g (by decide)
  have d : Seq [input] (ex 114 ImageReduction.input) := by
    apply Seq.obtainEx (s.mp k) _ (fresh (by decide)) (by decide)
    let Γ := [c,input]
    have w : Seq Γ c := Seq.top
    have b : Seq Γ (neg (eq 101 I)) := by
      apply Seq.deny _ n.weak.weak
      have e : Seq (eq 101 I::Γ) (eq 101 I) := Seq.top
      exact eqMove e w.second.first.weak (by decide)
    have a := Seq.pair h.first.weak (Seq.pair m.weak (Seq.pair w.second.first b))
    apply Seq.deny a.weak
    let z := all 114 (neg ImageReduction.input)
    have t : Seq (z::Γ) z := Seq.top
    exact t.inst 101 (by decide)
  exact d.intro.proof

def projected := ex 114 (ex 112 (conj (edge 110 g 114)
  (conj (Composition.equation 112) (ImageReduction.rebase halfTicket))))

def ticket : Rule input projected := by
  have h : Seq [input] (ex 114 ImageReduction.input) := (Seq.mp.liftTree supply).mp Seq.top
  have r : Seq [input] projected := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have v : Seq [ImageReduction.input,input] ImageReduction.input := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree ImageReduction.ticket).mp v) _
      (fresh (by decide)) (by decide)
    exact Seq.witness 114 (Seq.witness 112 (Seq.pair v.second.second.first.weak Seq.top))
  exact r.intro.proof

#check nonunit
#check ticket
#print axioms ticket
end LTF.UP1.ImageLive
