import LTF.C.ChainTail
import LTF.C.SuccTrans
import LTF.C.Induction
import LTF.C.Atom

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-! Internal induction on the entries of the concrete sequence. -/
namespace LTF.C.Hilbert.CriticalMove
open Formula
open EntryCanon (query)

def fixes := all 20 (imp (mem 20 9) (query 5 20 20))
def linear := all 20 (all 21 (imp (conj (mem 20 1) (mem 21 1))
  (imp (neg (imp (neg (mem 20 21)) (eq 20 21))) (mem 21 20))))
def given := conj (mem 9 1) (conj (neg (query 5 9 9)) (conj fixes linear))
def members := all 20 (all 21 (all 22 (all 23
  (imp (conj (query 5 20 22) (query 5 21 23)) (iff (mem 20 21) (mem 22 23))))))
def result := all 20 (imp (mem 20 1) (imp (query 5 9 20) (mem 9 20)))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def single (t : Nat) :=
  all 3 (iff (mem 3 t) (imp (neg (eq 3 20)) (eq 3 20)))

/-- Foundation on the singleton of 20. -/
def noSelf : Tree (neg (mem 20 20)) := by
  have s : Seq [] (ex 2 (single 2)) :=
    ((Seq.ax .pair).inst 20 (by decide)).inst 20 (by decide)
  have h : Seq [] (ex 30 (single 30)) := Alpha.convert s (by decide)
  have d : Seq [] (neg (mem 20 20)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have t : Seq [single 30] (single 30) := Seq.top
    have tt : Seq [single 30] (iff (mem 20 30) (imp (neg (eq 20 20)) (eq 20 20))) :=
      t.inst 20 (by decide)
    have a := tt.second.mp (Seq.intro (Seq.ax (.refl 20)))
    have has : Seq [single 30] (neg (all 7 (neg (mem 7 30)))) := by
      have n : Seq [all 7 (neg (mem 7 30)),single 30] (all 7 (neg (mem 7 30))) := Seq.top
      exact Seq.deny a.weak (n.inst 20 (by decide))
    have u := (foundationAt 30 (by decide)).mp has
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have b : Seq [memberMin 30,single 30] (memberMin 30) := Seq.top
    have f : Seq [single 30] (iff (mem 1 30) (imp (neg (eq 1 20)) (eq 1 20))) :=
      t.inst 1 (by decide)
    have eqn := f.first.weak.mp b.first
    have y : Seq [memberMin 30,single 30] (eq 1 20) := Seq.raa (eqn.weak.mp Seq.top) Seq.top
    have m : Seq [memberMin 30,single 30] (imp (mem 20 1) (neg (mem 20 30))) :=
      b.second.inst 20 (by decide)
    have v : Seq [memberMin 30,single 30] (imp (mem 20 20) (neg (mem 20 30))) :=
      eqMove y m (by decide)
    exact Seq.deny a.weak.weak (v.weak.mp Seq.top)
  exact d.proof

private def ctx := [query 5 9 20,mem 20 1,members,given]
private def distinct : Seq ctx (neg (eq 9 20)) := by
  have t : Seq ctx given := Seq.top.weak.weak.weak
  have q : Seq ctx (query 5 9 20) := Seq.top
  have e : Seq (eq 9 20::ctx) (eq 9 20) := Seq.top
  have a : Seq (eq 9 20::ctx) (query 5 20 20) := eqMove e q.weak (by decide)
  have b : Seq (eq 9 20::ctx) (neg (query 5 20 20)) :=
    eqMove e t.second.first.weak (by decide)
  exact Seq.deny a b

private def notBelow : Seq ctx (neg (mem 20 9)) := by
  have h : Seq ctx given := Seq.top.weak.weak.weak
  have t : Seq ctx members := Seq.top.weak.weak
  have v : Seq ctx (imp (conj (query 5 20 20) (query 5 9 20)) (iff (mem 20 9) (mem 20 20))) :=
    ((t.spec.inst 9 (by decide)).inst 20 (by decide)).inst 20 (by decide)
  have f : Seq (mem 20 9::ctx) (query 5 20 20) := h.second.second.first.spec.weak.mp Seq.top
  have loop := (v.weak.mp (Seq.pair f Seq.top.weak)).first.mp Seq.top
  exact Seq.deny loop (Seq.mp.liftTree noSelf)

def up : Tree (imp given (imp members result)) := by
  have h : Seq ctx given := Seq.top.weak.weak.weak
  have l : Seq ctx (imp (conj (mem 9 1) (mem 20 1))
      (imp (neg (imp (neg (mem 9 20)) (eq 9 20))) (mem 20 9))) :=
    (h.second.second.second.inst 9 (by decide)).inst 20 (by decide)
  have k := l.mp (Seq.pair h.first Seq.top.weak)
  have le : Seq ctx (imp (neg (mem 9 20)) (eq 9 20)) :=
    Seq.raa (k.weak.mp Seq.top) notBelow.weak
  have lt : Seq ctx (mem 9 20) := Seq.raa (le.weak.mp Seq.top) distinct.weak
  exact (Seq.gen 20 lt.intro.intro (fresh (by decide))).intro.intro.proof

end LTF.C.Hilbert.CriticalMove

namespace LTF.C.Hilbert.NatTrans
open Formula
open RankRule (D)
open Statement (inductiveAtZero)

private def pred := conj inductiveAtZero (transitive 0)
private def natAt (x : Nat) := inductiveAtZero.change 0 x

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def start : Tree (Induction.base pred) := by
  let Δ := [vacuous 4]
  have e : Seq Δ (vacuous 4) := Seq.top
  have n : Seq Δ (neg (mem 1 4)) := e.inst 1 (by decide)
  have t : Seq Δ (transitive 4) := Seq.gen 1
    (Seq.intro (Seq.boom Seq.top n.weak)) (fresh (by decide))
  have k : Seq Δ (natAt 4) := (Seq.mp.liftTree Induction.natBase).spec.mp e
  exact Tree.generalize 4 (Seq.pair k t).intro.proof

private def advance : Tree (Induction.step pred) := by
  let Δ := [succAt 4 5, conj (natAt 4) (transitive 4)]
  have s : Seq Δ (succAt 4 5) := Seq.top
  have m : Seq Δ (conj (natAt 4) (transitive 4)) := Seq.top.weak
  have u := Tree.generalize 30 (Tree.generalize D SuccTrans.transfer)
  have t : Seq Δ (imp (transitive 4) (imp (succAt 4 5)
      (conj (transitive 5) (mem 4 5)))) :=
    ((Seq.mp.liftTree u).inst 4 (by decide)).inst 5 (by decide)
  have v := ((t.mp m.second).mp s).first
  have n : Seq Δ (natAt 5) :=
    ((Seq.mp.liftTree Induction.natStep).spec.mp m.first).spec.mp s
  have d := Seq.gen 5 (Seq.pair n v).intro (fresh (by decide))
  exact Tree.generalize 4 d.intro.proof

def derive : Tree (imp Statement.inductiveAtZero (transitive 0)) := by
  have h := Induction.proof pred ⟨by decide,by decide,by decide,by decide,by decide⟩
  have i := (Tree.mp (Tree.mp h start) advance).specSelf
  have p : Seq [inductiveAtZero] pred := (Seq.mp.liftTree i).mp Seq.top
  exact p.second.intro.proof

end LTF.C.Hilbert.NatTrans

namespace LTF.C.Hilbert.InitialIndex
open Formula
open ChainTail (image)

def initial := conj (vacuous 8) (ChainTail.atIndex 8 9)

def test (i : Nat) := imp (mem i 6) (all 26 (imp (ChainTail.atIndex i 26)
  (all 28 (imp (mem 28 1) (imp (image 26 28) (mem 26 28))))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def ctx := [ChainTail.atIndex 4 26,mem 4 6,vacuous 4,CriticalMove.result,ChainTail.single,initial]
private def uniqueAtZero := conj (ChainTail.atIndex 4 37) (all 38 (imp (ChainTail.atIndex 4 38) (eq 37 38)))

private def identify : Seq ctx (eq 9 26) := by
  have t : Seq ctx initial := Seq.top.weak.weak.weak.weak.weak
  have m : Seq ctx ChainTail.single := Seq.top.weak.weak.weak.weak
  have y : Seq ctx (ChainTail.atIndex 4 26) := Seq.top
  have u : Seq ctx (imp (mem 4 6) (ex 37 uniqueAtZero)) := m.inst 4 (by decide)
  have z : Seq ctx (eq 8 4) := ((Seq.mp.liftTree emptyUnique).mp t.first).mp Seq.top.weak.weak
  have x : Seq ctx (ChainTail.atIndex 4 9) := eqMove z t.second (by decide)
  apply Seq.obtainEx (u.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
  have p : Seq (uniqueAtZero::ctx) uniqueAtZero := Seq.top
  have a : Seq (uniqueAtZero::ctx) (imp (ChainTail.atIndex 4 9) (eq 37 9)) :=
    p.second.inst 9 (by decide)
  have b : Seq (uniqueAtZero::ctx) (imp (ChainTail.atIndex 4 26) (eq 37 26)) :=
    p.second.inst 26 (by decide)
  exact eqMove (a.mp x.weak) (b.mp y.weak) (by decide)

def derive : Tree (imp initial (imp ChainTail.single (imp CriticalMove.result
    (all 4 (imp (vacuous 4) (test 4)))))) := by
  have t : Seq ctx CriticalMove.result := Seq.top.weak.weak.weak
  have u : Seq ctx (imp (mem 28 1) (imp (image 9 28) (mem 9 28))) := t.inst 28 (by decide)
  have v : Seq ctx (imp (mem 28 1) (imp (image 26 28) (mem 26 28))) :=
    eqMove identify u (by decide)
  have w := Seq.gen 28 v (fresh (by decide))
  have d := Seq.gen 26 w.intro (fresh (by decide))
  exact (Seq.gen 4 d.intro.intro (fresh (by decide))).intro.intro.intro.proof

end LTF.C.Hilbert.InitialIndex

namespace LTF.C.Hilbert.Predecessor
open Formula
open ChainTail (laws image)

def result :=
  all 24 (all 25 (imp (succAt 24 25) (imp (mem 25 6)
    (conj (mem 24 6) (all 26 (imp (ChainTail.atIndex 25 26)
      (ex 27 (conj (ChainTail.atIndex 24 27) (image 27 26)))))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def outer := [mem 25 6,succAt 24 25,laws,transitive 0]

private def previous : Seq outer (conj (mem 24 0) (mem 24 6)) := by
  have d : Seq outer laws := Seq.top.weak.weak
  have t : Seq outer (transitive 0) := Seq.top.weak.weak.weak
  have s : Seq outer (succAt 24 25) := Seq.top.weak
  have j : Seq outer (mem 25 6) := Seq.top
  have v : Seq outer (iff (mem 24 25) (imp (neg (mem 24 24)) (eq 24 24))) :=
    s.inst 24 (by decide)
  have k := v.second.mp (Seq.intro (Seq.ax (.refl 24)))
  have r : Seq outer (iff (mem 25 6) (imp (neg (mem 25 0)) (eq 25 0))) :=
    d.first.inst 25 (by decide)
  have a : Seq outer (imp (mem 25 0) (all 2 (imp (mem 2 25) (mem 2 0)))) :=
    t.inst 25 (by decide)
  have b : Seq (mem 25 0::outer) (imp (mem 24 25) (mem 24 0)) :=
    (a.weak.mp Seq.top).inst 24 (by decide)
  have n : Seq (neg (mem 24 0)::outer) (neg (mem 25 0)) :=
    Seq.deny ((b.mp k.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have e := (r.first.mp j).weak.mp n
  have c : Seq (neg (mem 24 0)::outer) (mem 24 0) := eqMove e k.weak (by decide)
  have w : Seq outer (mem 24 0) := Seq.raa c Seq.top
  have z : Seq outer (iff (mem 24 6) (imp (neg (mem 24 0)) (eq 24 0))) :=
    d.first.inst 24 (by decide)
  exact Seq.pair w (z.second.mp (Seq.intro (Seq.boom w.weak Seq.top)))

private def choice := conj (ChainTail.atIndex 25 37) (all 38 (imp (ChainTail.atIndex 25 38) (eq 37 38)))
private def pair := ChainTail.segment 24 25 27 28
private def goal := ex 27 (conj (ChainTail.atIndex 24 27) (image 27 26))
private def glue : Tree (imp choice (imp (ChainTail.atIndex 25 26) (imp pair goal))) := by
  let Δ := [pair,ChainTail.atIndex 25 26,choice]
  have d : Seq Δ choice := Seq.top.weak.weak
  have h : Seq Δ pair := Seq.top
  have a : Seq Δ (imp (ChainTail.atIndex 25 28) (eq 37 28)) := d.second.inst 28 (by decide)
  have b : Seq Δ (imp (ChainTail.atIndex 25 26) (eq 37 26)) := d.second.inst 26 (by decide)
  have e : Seq Δ (eq 28 26) := eqMove (a.mp h.second.first.first) (b.mp Seq.top.weak) (by decide)
  have y : Seq Δ (image 27 26) := eqMove e h.second.second (by decide)
  exact (Seq.witness 27 (Seq.pair h.first.first y)).intro.intro.intro.proof

def derive : Tree (imp (transitive 0) (imp laws result)) := by
  have h : Seq outer laws := Seq.top.weak.weak
  have r := h.second.second
  have u := ((Seq.mp.liftTree ChainTail.extract).mp r.first).mp r.second
  have t : Seq outer (imp (mem 24 0) (imp (succAt 24 25)
      (ex 33 (ex 34 (ChainTail.segment 24 25 33 34))))) :=
    (u.inst 24 (by decide)).inst 25 (by decide)
  have p : Seq outer (ex 27 (ex 28 pair)) :=
    (Seq.mp.liftTree (Alpha.sound 64 (ex 33 (ex 34 (ChainTail.segment 24 25 33 34)))
      (ex 27 (ex 28 pair)) (by decide))).mp ((t.mp previous.first).mp Seq.top.weak)
  have y : Seq outer (imp (mem 25 6) (ex 37 choice)) :=
    h.second.first.inst 25 (by decide)
  have m := y.mp Seq.top
  have q : Seq (ChainTail.atIndex 25 26::outer) goal := by
    apply Seq.obtainEx m.weak _ (fresh (by decide)) (by decide)
    have d : Seq (choice::ChainTail.atIndex 25 26::outer) (imp pair goal) :=
      ((Seq.mp.liftTree glue).mp Seq.top).mp Seq.top.weak
    apply Seq.obtainEx p.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact d.weak.weak.mp Seq.top
  have v := Seq.pair previous.second (Seq.gen 26 q.intro (fresh (by decide)))
  have k := Seq.gen 25 v.intro.intro (fresh (by decide))
  exact (Seq.gen 24 k (fresh (by decide))).intro.intro.proof

end LTF.C.Hilbert.Predecessor

/-! The growth invariant quantifies over all images lying below the
domain height. Slot 5 stores the embedding, whereas the induction rule
uses 5 for a successor. We move the graph parameter outside the rule,
prove the induction, and change the parameter back after discharge. -/
namespace LTF.C.Hilbert.Growth
open Formula
open InitialIndex (initial test)
open ChainTail (image ranged)
open CriticalMove (members)

def base := all 4 (imp (vacuous 4) (test 4))
def step := all 24 (imp (test 24) (all 25 (imp (succAt 24 25) (test 25))))
def conclusion := Induction.result (test 0)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def prev := conj (ChainTail.atIndex 24 27) (image 27 26)
private def ctx := [image 26 28,mem 28 1,ChainTail.atIndex 25 26,mem 25 6,succAt 24 25,test 24,
  members,ranged,Predecessor.result]
private def grows : Seq ctx (mem 26 28) := by
  have a : Seq ctx (image 26 28) := Seq.top
  have t : Seq ctx (ChainTail.atIndex 25 26) := Seq.top.weak.weak
  have j : Seq ctx (mem 25 6) := Seq.top.weak.weak.weak
  have i : Seq ctx (succAt 24 25) := Seq.top.weak.weak.weak.weak
  have d : Seq ctx (test 24) := Seq.top.weak.weak.weak.weak.weak
  have m : Seq ctx members := Seq.top.weak.weak.weak.weak.weak.weak
  have r : Seq ctx ranged := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have p : Seq ctx Predecessor.result := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have z := (p.spec.spec.mp i).mp j
  have g : Seq ctx (imp (ChainTail.atIndex 25 26) (mem 26 1)) :=
    (r.inst 25 (by decide)).inst 26 (by decide)
  have l : Seq ctx (imp (ChainTail.atIndex 24 27)
      (all 28 (imp (mem 28 1) (imp (image 27 28) (mem 27 28))))) :=
    (d.mp z.first).inst 27 (by decide)
  have u : Seq ctx (imp (conj (image 27 26) (image 26 28))
      (iff (mem 27 26) (mem 26 28))) :=
    (((m.inst 27 (by decide)).inst 26 (by decide)).inst 26 (by decide)).inst 28 (by decide)
  apply Seq.obtainEx (z.second.spec.mp t) _ (fresh (by decide)) (by decide)
  have b : Seq (prev::ctx) prev := Seq.top
  have k : Seq (prev::ctx) (imp (mem 26 1) (imp (image 27 26) (mem 27 26))) :=
    (l.weak.mp b.first).inst 26 (by decide)
  exact (u.weak.mp (Seq.pair b.second a.weak)).first.mp ((k.mp (g.mp t).weak).mp b.second)

def advance : Tree (imp Predecessor.result (imp ranged (imp members step))) := by
  have a := Seq.gen 28 grows.intro.intro (fresh (by decide))
  have b := Seq.gen 26 a.intro (fresh (by decide))
  have c := Seq.gen 25 b.intro.intro (fresh (by decide))
  exact (Seq.gen 24 c.intro (fresh (by decide))).intro.intro.intro.proof

private def inv := (test 0).change 5 50
private def swapped : Tree (imp (base.change 5 50)
    (imp (step.change 5 50) (conclusion.change 5 50))) := by
  let Γ := [step.change 5 50,base.change 5 50]
  have b : Seq Γ (Induction.base inv) := Seq.top.weak
  have a : Seq Γ (step.change 5 50) := Seq.top
  have s : Seq Γ (Induction.step inv) := (Seq.mp.liftTree
    (Alpha.sound 64 (step.change 5 50) (Induction.step inv) (by decide))).mp a
  have u := Induction.proof inv ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree u).mp b).mp s).intro.intro.proof

def run : Tree (imp base (imp step conclusion)) := by
  have a : Seq [] (all 50 (imp (base.change 5 50)
      (imp (step.change 5 50) (conclusion.change 5 50)))) := ⟨Tree.generalize 50 swapped⟩
  exact (a.inst 5 (by decide)).proof

def inputs := conj Statement.inductiveAtZero (conj ChainTail.laws
  (conj initial (conj CriticalMove.given members)))

def derive : Tree (imp inputs conclusion) := by
  have h : Seq [inputs] inputs := Seq.top
  have d := h.second.first
  have m := h.second.second.second.second
  have t := (Seq.mp.liftTree NatTrans.derive).mp h.first
  have p := ((Seq.mp.liftTree Predecessor.derive).mp t).mp d
  have g := ((Seq.mp.liftTree CriticalMove.up).mp h.second.second.second.first).mp m
  have a := (((Seq.mp.liftTree InitialIndex.derive).mp h.second.second.first).mp d.second.first).mp g
  have b := (((Seq.mp.liftTree advance).mp p).mp d.second.second.first).mp m
  exact (((Seq.mp.liftTree run).mp a).mp b).intro.proof

end LTF.C.Hilbert.Growth

namespace LTF.C.Hilbert.Motion
open Formula
open EntryCanon (query)

def pair := conj (query 5 3 4) (query 5 61 62)
def onPairs (r : Formula) := all 3 (all 61 (all 4 (all 62 (imp pair r))))
def localTests := onPairs (Height.block Atom.witnesses Atom.given)

private theorem fresh {k : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs k) = true) : Fresh k Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- The two coordinates are arbitrary, including equal coordinates.
The hidden witnesses may depend on both embedding graph entries. -/
def members : Tree (imp localTests CriticalMove.members) := by
  have h : Seq [localTests] localTests := Seq.top
  have m : Seq [Atom.given] Atom.result := (Seq.mp.liftTree Atom.preserve).mp Seq.top
  have z := Height.unpack Atom.witnesses m (by decide)
  have t : Seq [localTests] (onPairs Atom.result) := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.gen 62 _ (fresh (by decide))
    apply Seq.intro
    exact (Seq.mp.liftTree z.intro.proof).mp (h.spec.spec.spec.spec.weak.mp Seq.top)
  have d : Seq [localTests] CriticalMove.members :=
    (Seq.mp.liftTree (Alpha.sound 64 (onPairs Atom.result) CriticalMove.members (by decide))).mp t
  exact d.intro.proof

end LTF.C.Hilbert.Motion
end
