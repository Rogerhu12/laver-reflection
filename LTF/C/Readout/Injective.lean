import LTF.C.Readout.Cover

/-!
# Injectivity up to and including the first return

If an entry is repeated then every subsequent entry is repeated as well.
The proof only shifts the two occurrences by one. At the first return
this would give an earlier occurrence of the unit.
-/
namespace LTF.C.Hilbert.Readout.OrbitInjective
open Formula
open Descent (edge I)
open Orbit (Q)
open Stage (g mul elt)
open OrbitCover (le interval)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def nat (i : Nat) := inductiveAtZero.change 0 i
private def firstAt (i x : Nat) := conj (mem 16 i) (edge Q 16 x)
private def same (i x : Nat) := conj (edge Q i x) (ex 16 (firstAt i x))
def repeated (i : Nat) := ex 3 (same i 3)

private def successor : Tree (imp (nat 16) (ex 15 (succAt 16 15))) := by
  have k : Seq [nat 16] (imp (nat 16) (ex 5 (succAt 16 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 16 (by decide)
  have v : Seq [nat 16] (ex 15 (succAt 16 15)) := by
    apply Seq.deny _ (k.mp Seq.top).weak
    let a := all 15 (neg (succAt 16 15))
    have h : Seq [a,nat 16] a := Seq.top
    exact Seq.gen 5 (h.inst 5 (by decide)) (fresh (by decide))
  exact v.intro.proof

private def data := conj Orbit.indices (conj LeftGraph.laws
  (conj (elt g) Distribution.inhabited))
private def ctx := [firstAt 4 3,same 4 3,succAt 4 5,data]
private def shifted := mul 3 g 48::succAt 16 15::ctx

private def shiftEntries : Seq shifted (conj (edge Q 5 48) (edge Q 15 48)) := by
  have h : Seq shifted data := Seq.top.weak.weak.weak.weak.weak
  have a : Seq shifted (firstAt 4 3) := Seq.top.weak.weak
  have b : Seq shifted (same 4 3) := Seq.top.weak.weak.weak
  have f := h.second.first.second.second.second
  have v : Seq shifted (imp (edge Q 16 3)
      (all 5 (imp (succAt 16 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))) :=
    (f.inst 16 (by decide)).spec
  have w : Seq shifted (imp (edge Q 4 3)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))) :=
    (f.inst 4 (by decide)).spec
  have m : Seq shifted (imp (succAt 16 15) (all 4 (iff (edge Q 15 4) (mul 3 g 4)))) :=
    (v.mp a.second).inst 15 (by decide)
  have r : Seq shifted (iff (edge Q 15 48) (mul 3 g 48)) :=
    (m.mp Seq.top.weak).inst 48 (by decide)
  have s : Seq shifted (iff (edge Q 5 48) (mul 3 g 48)) :=
    ((w.mp b.first).spec.mp Seq.top.weak.weak.weak.weak).inst 48 (by decide)
  exact Seq.pair (s.second.mp Seq.top) (r.second.mp Seq.top)

private def shiftOrder : Seq shifted (mem 15 5) := by
  have h : Seq shifted data := Seq.top.weak.weak.weak.weak.weak
  have a : Seq shifted (firstAt 4 3) := Seq.top.weak.weak
  have b : Seq shifted (same 4 3) := Seq.top.weak.weak.weak
  have s : Seq shifted (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have t : Seq shifted (iff (mem 15 5) (le 15 4)) := s.inst 15 (by decide)
  have n : Seq shifted (iff (nat 4) (ex 3 (edge Q 4 3))) := h.first.inst 4 (by decide)
  have z : Seq shifted (imp (nat 4) (interval 4)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 4 (by decide)
  have p := z.mp (n.second.mp (Seq.witness 3 b.first))
  have r : Seq shifted (imp (mem 16 4) (imp (succAt 16 15) (le 15 4))) :=
    p.second.spec.inst 15 (by decide)
  exact t.second.mp ((r.mp a.first).mp Seq.top.weak)

private def newEntry : Seq shifted (repeated 5) := by
  have a := shiftEntries
  have k : Seq shifted (ex 16 (firstAt 5 48)) := by
    apply Seq.deny (Seq.pair shiftOrder a.second).weak
    let d := all 16 (neg (firstAt 5 48))
    exact (Seq.top : Seq (d::shifted) d).inst 15 (by decide)
  apply Seq.deny (Seq.pair a.first k).weak
  let d := all 3 (neg (same 5 3))
  exact (Seq.top : Seq (d::shifted) d).inst 48 (by decide)

private def advance : Seq ctx (repeated 5) := by
  have a : Seq ctx (firstAt 4 3) := Seq.top
  have h : Seq ctx data := Seq.top.weak.weak.weak
  have n : Seq ctx (iff (nat 16) (ex 3 (edge Q 16 3))) := h.first.inst 16 (by decide)
  have t : Seq ctx (imp (edge Q 16 3) (elt 3)) :=
    (h.second.first.second.first.inst 16 (by decide)).spec
  have p : Seq ctx (imp (conj (elt 3) (elt g)) (ex 48 (mul 3 g 48))) :=
    (h.second.second.second.inst 3 (by decide)).inst g (by decide)
  have r := p.mp (Seq.pair (t.mp a.second) h.second.second.first)
  have k := (Seq.mp.liftTree successor).mp (n.second.mp (Seq.witness 3 a.second))
  apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
  exact Seq.obtainEx r.weak newEntry (fresh (by decide)) (by decide)

private def shift : Tree (imp data (imp (succAt 4 5) (imp (repeated 4) (repeated 5)))) := by
  have s : Seq [same 4 3,succAt 4 5,data] (same 4 3) := Seq.top
  have z := Seq.obtainEx s.second advance (fresh (by decide)) (by decide)
  have f : Seq [repeated 4,succAt 4 5,data] (repeated 5) :=
    Seq.obtainEx Seq.top (z.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact f.intro.intro.intro.proof

private def extendsTo (i : Nat) :=
  all 63 (imp (le 63 i) (imp (repeated 63) (repeated i)))

private def initial : Tree (Induction.base (extendsTo 0)) := by
  let Γ := [repeated 63,le 63 4,vacuous 4]
  have z : Seq Γ (neg (mem 63 4)) :=
    (Seq.top.weak.weak : Seq Γ (vacuous 4)).inst 63 (by decide)
  have t : Seq Γ (le 63 4) := Seq.top.weak
  have p : Seq Γ (repeated 4) :=
    eqMove (t.mp z) (Seq.top : Seq Γ (repeated 63)) (by decide)
  exact Tree.generalize 4 (Seq.gen 63 p.intro.intro (fresh (by decide))).intro.proof

private def increment : Tree (imp data (Induction.step (extendsTo 0))) := by
  let Γ := [repeated 63,le 63 5,succAt 4 5,extendsTo 4,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak
  have p : Seq Γ (repeated 63) := Seq.top
  have t : Seq Γ (le 63 5) := Seq.top.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak
  have e : Seq Γ (extendsTo 4) := Seq.top.weak.weak.weak
  have m : Seq Γ (iff (mem 63 5) (le 63 4)) := s.inst 63 (by decide)
  have u := ((Seq.mp.liftTree shift).mp h).mp s
  let Δ := neg (repeated 5)::Γ
  have a : Seq Δ (neg (mem 63 5)) :=
    Seq.deny (u.weak.weak.mp ((e.spec.weak.weak.mp (m.first.weak.weak.mp Seq.top)).mp p.weak.weak))
      Seq.top.weak
  have b : Seq Δ (repeated 5) := eqMove (t.weak.mp a) p.weak (by decide)
  have r : Seq Γ (repeated 5) := Seq.raa b Seq.top
  have k := Seq.gen 63 r.intro.intro (fresh (by decide))
  have q := Seq.gen 5 k.intro (fresh (by decide))
  exact (Seq.gen 4 q.intro (fresh (by decide))).intro.proof

def propagate : Tree (imp Reduction.data (Induction.result (extendsTo 0))) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have g := (Seq.mp.liftTree LeftGraph.derive).mp h
  have core := h.second.first
  have d : Seq [Reduction.data] data :=
    Seq.pair h.second.second.second.first.second.first (Seq.pair g
      (Seq.pair core.first.second ((Seq.mp.liftTree Distribution.outputs).mp core.second.first).first))
  have i := Induction.proof (extendsTo 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree i).mp (Seq.mp.liftTree initial)).mp
    ((Seq.mp.liftTree increment).mp d)).intro.proof

private def last : Tree (imp LeftGraph.single (imp Reduction.positive (neg (repeated 1)))) := by
  let Γ := [firstAt 1 3,same 1 3,Reduction.positive,LeftGraph.single]
  have s : Seq Γ LeftGraph.single := Seq.top.weak.weak.weak
  have a : Seq Γ Reduction.positive := Seq.top.weak.weak
  have u : Seq Γ (firstAt 1 3) := Seq.top
  have v : Seq Γ (same 1 3) := Seq.top.weak
  have t : Seq Γ (imp (edge Q 1 3) (imp (edge Q 1 I) (eq 3 I))) :=
    ((s.inst 1 (by decide)).spec).inst I (by decide)
  have k : Seq Γ (imp (mem 16 1) (neg (edge Q 16 I))) :=
    a.second.second.inst 16 (by decide)
  have y : Seq Γ (edge Q 16 I) := eqMove ((t.mp v.first).mp a.second.first) u.second (by decide)
  let Δ := [same 1 3,Reduction.positive,LeftGraph.single]
  have b : Seq Δ (neg (firstAt 1 3)) := Seq.deny y (k.mp u.first)
  have z : Seq Δ (same 1 3) := Seq.top
  have l : Seq Δ (neg (ex 16 (firstAt 1 3))) :=
    Seq.deny (Seq.gen 16 b (fresh (by decide))).weak Seq.top
  have w : Seq [Reduction.positive,LeftGraph.single] (neg (repeated 1)) :=
    Seq.deny (Seq.gen 3 (Seq.deny z.second l) (fresh (by decide))).weak Seq.top
  exact w.intro.intro.proof

private def cmp (i : Nat) := imp (neg (mem 18 i)) (le i 18)

private def cmpBase : Tree (imp (interval 18) (Induction.base (cmp 0))) := by
  have t : Seq [interval 18] (interval 18) := Seq.top
  have z : Seq [interval 18] (imp (vacuous 4) (le 4 18)) := t.first.inst 4 (by decide)
  have k : Seq [vacuous 4,interval 18] (cmp 4) := (z.weak.mp Seq.top).weak.intro
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

private def cmpStep : Tree (imp (interval 18) (Induction.step (cmp 0))) := by
  let Γ := [neg (mem 18 5),succAt 4 5,cmp 4,interval 18]
  have v : Seq Γ (interval 18) := Seq.top.weak.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have t : Seq Γ (cmp 4) := Seq.top.weak.weak
  have n : Seq Γ (neg (mem 18 5)) := Seq.top
  have m : Seq Γ (iff (mem 18 5) (le 18 4)) := s.inst 18 (by decide)
  have a : Seq Γ (neg (mem 18 4)) := by
    apply Seq.deny _ n.weak
    apply m.second.weak.mp
    exact Seq.intro (Seq.boom Seq.top.weak Seq.top)
  have b : Seq Γ (mem 4 5) :=
    (show Seq Γ (iff (mem 4 5) (le 4 4)) from s.inst 4 (by decide)).second.mp
      (Seq.intro (Seq.ax (.refl 4)))
  have d : Seq Γ (mem 4 18) := by
    have w : Seq (neg (mem 4 18)::Γ) (mem 18 5) :=
      eqMove ((t.mp a).weak.mp Seq.top) b.weak (by decide)
    exact Seq.raa w n.weak
  have r : Seq Γ (imp (mem 4 18) (imp (succAt 4 5) (le 5 18))) :=
    (v.second.inst 4 (by decide)).inst 5 (by decide)
  have z := Seq.gen 5 ((r.mp d).mp s).intro.intro (fresh (by decide))
  exact (Seq.gen 4 z.intro (fresh (by decide))).intro.proof

def compareAt : Tree (imp (nat 18) (Induction.result (cmp 0))) := by
  have h : Seq [nat 18] (imp (nat 18) (interval 18)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 18 (by decide)
  have d := h.mp Seq.top
  have i := Induction.proof (cmp 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree i).mp ((Seq.mp.liftTree cmpBase).mp d)).mp
    ((Seq.mp.liftTree cmpStep).mp d)).intro.proof

private def clean := all 63 (imp (le 63 1) (neg (repeated 63)))
private def enough := conj Orbit.indices clean

private def withoutRepeats :
    Tree (imp Reduction.data (imp Reduction.positive enough)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak
  have p : Seq Γ Reduction.positive := Seq.top
  have s := ((Seq.mp.liftTree LeftGraph.derive).mp d).second.second.first
  have n := ((Seq.mp.liftTree last).mp s).mp p
  have f : Seq Γ (imp (nat 1) (extendsTo 1)) :=
    ((Seq.mp.liftTree propagate).mp d).inst 1 (by decide)
  have a := (f.mp p.first).spec
  have z : Seq Γ clean := by
    apply Seq.gen 63 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.deny ((a.weak.mp Seq.top).weak.mp Seq.top) n.weak.weak
  exact (Seq.pair d.second.second.second.first.second.first z).intro.intro.proof

private def exclude : Tree (imp clean (all 63 (all 64 (all 60
    (imp (le 63 1) (imp (edge Q 63 60) (imp (edge Q 64 60) (neg (mem 64 63))))))))) := by
  let Γ := [mem 64 63,edge Q 64 60,edge Q 63 60,le 63 1,clean]
  have l : Seq Γ (le 63 1) := Seq.top.weak.weak.weak
  have u : Seq Γ (edge Q 63 60) := Seq.top.weak.weak
  have v : Seq Γ (edge Q 64 60) := Seq.top.weak
  have h : Seq Γ clean := Seq.top.weak.weak.weak.weak
  have t : Seq Γ (ex 16 (firstAt 63 60)) := by
    apply Seq.deny (Seq.pair (Seq.top : Seq Γ (mem 64 63)) v).weak
    let z := all 16 (neg (firstAt 63 60))
    exact (Seq.top : Seq (z::Γ) z).inst 64 (by decide)
  have w : Seq Γ (repeated 63) := by
    apply Seq.deny (Seq.pair u t).weak
    let z := all 3 (neg (same 63 3))
    exact (Seq.top : Seq (z::Γ) z).inst 60 (by decide)
  have e : Seq [edge Q 64 60,edge Q 63 60,le 63 1,clean] (neg (mem 64 63)) :=
    Seq.deny w (h.spec.mp l)
  have a := Seq.gen 60 e.intro.intro.intro (fresh (by decide))
  have b := Seq.gen 64 a (fresh (by decide))
  exact (Seq.gen 63 b (fresh (by decide))).intro.proof

def injective := all 63 (all 64 (all 60 (imp (le 63 1) (imp (le 64 1)
  (imp (edge Q 63 60) (imp (edge Q 64 60) (eq 63 64)))))))

private def ctx₂ := [edge Q 64 60,edge Q 63 60,le 64 1,le 63 1,enough]

private def compareIndices : Seq ctx₂ (imp (neg (mem 64 63)) (le 63 64)) := by
  have h : Seq ctx₂ enough := Seq.top.weak.weak.weak.weak
  have u : Seq ctx₂ (edge Q 63 60) := Seq.top.weak
  have v : Seq ctx₂ (edge Q 64 60) := Seq.top
  have p : Seq ctx₂ (iff (nat 63) (ex 3 (edge Q 63 3))) := h.first.inst 63 (by decide)
  have q : Seq ctx₂ (iff (nat 64) (ex 3 (edge Q 64 3))) := h.first.inst 64 (by decide)
  have a : Seq ctx₂ (nat 63) := by
    apply p.second.mp
    apply Seq.deny u.weak
    let z := all 3 (neg (edge Q 63 3))
    exact (Seq.top : Seq (z::ctx₂) z).inst 60 (by decide)
  have b : Seq ctx₂ (nat 64) := by
    apply q.second.mp
    apply Seq.deny v.weak
    let z := all 3 (neg (edge Q 64 3))
    exact (Seq.top : Seq (z::ctx₂) z).inst 60 (by decide)
  have f : Seq ctx₂ (imp (nat 64)
      (all 0 (imp inductiveAtZero (imp (neg (mem 64 0)) (le 0 64))))) :=
    (Seq.mp.liftTree (Tree.generalize 18 compareAt)).inst 64 (by decide)
  have k : Seq ctx₂ (imp (nat 63) (imp (neg (mem 64 63)) (le 63 64))) :=
    (f.mp b).inst 63 (by decide)
  exact k.mp a

private def conclude : Tree (imp enough injective) := by
  have h : Seq ctx₂ enough := Seq.top.weak.weak.weak.weak
  have u : Seq ctx₂ (edge Q 63 60) := Seq.top.weak
  have v : Seq ctx₂ (edge Q 64 60) := Seq.top
  have f := (Seq.mp.liftTree exclude).mp h.second
  have a := ((f.spec.spec.spec.mp Seq.top.weak.weak.weak).mp u).mp v
  have g : Seq ctx₂ (all 60 (imp (le 17 1)
      (imp (edge Q 17 60) (imp (edge Q 63 60) (neg (mem 63 17)))))) :=
    (f.inst 17 (by decide)).inst 63 (by decide)
  have k : Seq ctx₂ (all 60 (imp (le 64 1)
      (imp (edge Q 64 60) (imp (edge Q 63 60) (neg (mem 63 64)))))) :=
    (Seq.gen 17 g (fresh (by decide))).inst 64 (by decide)
  have b := ((k.spec.mp Seq.top.weak.weak).mp v).mp u
  have e := (compareIndices.mp a).mp b
  have z := Seq.gen 60 e.intro.intro.intro.intro (fresh (by decide))
  have w := Seq.gen 64 z (fresh (by decide))
  exact (Seq.gen 63 w (fresh (by decide))).intro.proof

def derive : Tree (imp Reduction.data (imp Reduction.positive injective)) := by
  have d : Seq [Reduction.positive,Reduction.data] Reduction.data := Seq.top.weak
  have t := ((Seq.mp.liftTree withoutRepeats).mp d).mp Seq.top
  exact ((Seq.mp.liftTree conclude).mp t).intro.intro.proof

end LTF.C.Hilbert.Readout.OrbitInjective
