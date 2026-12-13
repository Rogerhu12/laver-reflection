import LTF.UP1.Composition

/-! Transport of the left-power graph by an orbit endomorphism. Index
zero is unchanged, and every new value is pinned down using functionality
on the original orbit only. -/
namespace LTF.UP1.ImagePowers
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open Orbit (Q)
open LTF.U1 LTF.U1.Arithmetic
open Composition (equation link)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def output (x y : Nat) := conj (onOrbit y) (all 121 (imp (edge 110 x 121) (eq y 121)))
def values := all 119 (imp (onOrbit 119)
  (all 120 (imp (edge 110 119 120) (output 119 120))))

def unique : Rule (singleAt 110) values := by
  let Γ := [edge 110 119 120,onOrbit 119,singleAt 110]
  have h : Seq Γ (singleAt 110) := Seq.top.weak.weak
  let c := conj (onOrbit 101) (conj (edge 110 119 101)
    (all 102 (imp (edge 110 119 102) (eq 101 102))))
  have t : Seq Γ (imp (onOrbit 119) (ex 101 c)) := h.inst 119 (by decide)
  have d : Seq Γ (output 119 120) := by
    apply Seq.obtainEx (t.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    let Δ := c::Γ
    have w : Seq Δ c := Seq.top
    have f : Seq Δ (imp (edge 110 119 120) (eq 101 120)) :=
      w.second.second.inst 120 (by decide)
    have u : Seq Δ (imp (edge 110 119 121) (eq 101 121)) :=
      w.second.second.inst 121 (by decide)
    have e := f.mp (Seq.top.weak : Seq Δ (edge 110 119 120))
    have a : Seq Δ (onOrbit 120) := eqMove e w.first (by decide)
    have b : Seq Δ (imp (edge 110 119 121) (eq 120 121)) := eqMove e u (by decide)
    exact Seq.pair a (Seq.gen 121 b (fresh (by decide)))
  have s := Seq.gen 120 d.intro (fresh (by decide))
  exact (Seq.gen 119 s.intro (fresh (by decide))).intro.proof

def atIndex (i x : Nat) :=
  all 120 (iff (edge 112 i 120) (edge 110 x 120))
def agree := all 0 (all 119 (imp (edge Q 0 119) (atIndex 0 119)))

def compare : Rule (conj (equation 112) LeftGraph.single) agree := by
  let a := conj (equation 112) LeftGraph.single
  let Γ := [edge Q 0 119,a]
  have h : Seq Γ a := Seq.top.weak
  have e : Seq Γ (edge Q 0 119) := Seq.top
  have r : Seq Γ (iff (edge 112 0 120) (link 0 120)) :=
    (h.first.inst 0 (by decide)).inst 120 (by decide)
  have u : Seq Γ (imp (edge Q 0 119) (imp (edge Q 0 118) (eq 119 118))) :=
    (h.second.spec.inst 119 (by decide)).inst 118 (by decide)
  have t : Seq Γ (imp (edge 112 0 120) (edge 110 119 120)) := by
    apply Seq.intro
    apply Seq.obtainEx (r.first.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let c := conj (edge Q 0 118) (edge 110 118 120)
    let Δ := c::edge 112 0 120::Γ
    have p : Seq Δ c := Seq.top
    have b := (u.mp e).weak.weak.mp p.first
    apply Seq.raa p.second.weak
    have n : Seq (neg (edge 110 119 120)::Δ) (neg (edge 110 119 120)) := Seq.top
    exact eqMove b.weak n (by decide)
  have v : Seq Γ (imp (edge 110 119 120) (edge 112 0 120)) := by
    apply Seq.intro
    apply r.second.weak.mp
    let Δ := edge 110 119 120::Γ
    have b : Seq Δ (edge 110 119 120) := Seq.top
    apply Seq.deny (Seq.pair e.weak b).weak
    let n := all 118 (neg (conj (edge Q 0 118) (edge 110 118 120)))
    have w : Seq (n::Δ) n := Seq.top
    exact w.inst 119 (by decide)
  have d := Seq.gen 120 (Seq.pair t v) (fresh (by decide))
  have k := Seq.gen 119 d.intro (fresh (by decide))
  exact (Seq.gen 0 k (fresh (by decide))).intro.proof

def orbitHits := all 0 (all 119 (imp (edge Q 0 119) (onOrbit 119)))

def hits : Tree orbitHits := by
  let a := edge Q 0 119
  have h : Seq [a] a := Seq.top
  have d : Seq [a] (onOrbit 119) := by
    apply Seq.deny h.weak
    let n := all 13 (neg (edge Q 13 119))
    have u : Seq [n,a] n := Seq.top
    exact u.inst 0 (by decide)
  exact Tree.generalize 0 (Tree.generalize 119 d.intro.proof)

def indices := all 0 (iff Statement.inductiveAtZero (ex 3 (edge 112 0 3)))

private def definedAt := conj (equation 112) (conj Orbit.indices (singleAt 110))

private def forward : Rule definedAt (imp Statement.inductiveAtZero (ex 3 (edge 112 0 3))) := by
  let Γ := [Statement.inductiveAtZero,definedAt]
  have h : Seq Γ definedAt := Seq.top.weak
  have d := h.second.first.spec.first.mp (Seq.top : Seq Γ Statement.inductiveAtZero)
  have q : Seq Γ (ex 118 (edge Q 0 118)) := Alpha.convert d (by decide)
  let c := conj (onOrbit 101) (conj (edge 110 118 101)
    (all 102 (imp (edge 110 118 102) (eq 101 102))))
  have s : Seq Γ (imp (onOrbit 118) (ex 101 c)) := h.second.second.inst 118 (by decide)
  have t : Seq Γ (imp (edge Q 0 118) (onOrbit 118)) :=
    (Seq.mp.liftTree hits).spec.inst 118 (by decide)
  have r : Seq Γ (iff (edge 112 0 101) (link 0 101)) :=
    (h.first.inst 0 (by decide)).inst 101 (by decide)
  have b : Seq Γ (ex 3 (edge 112 0 3)) := by
    apply Seq.obtainEx q _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (s.weak.mp (t.weak.mp Seq.top)) _ (fresh (by decide)) (by decide)
    let Δ := c::edge Q 0 118::Γ
    have a : Seq Δ c := Seq.top
    have w : Seq Δ (link 0 101) := Seq.witness 118 (Seq.pair Seq.top.weak a.second.first)
    apply Seq.deny (r.second.weak.weak.mp w).weak
    let n := all 3 (neg (edge 112 0 3))
    have z : Seq (n::Δ) n := Seq.top
    exact z.inst 101 (by decide)
  exact b.intro.intro.proof

private def backward : Rule definedAt (imp (ex 3 (edge 112 0 3)) Statement.inductiveAtZero) := by
  let Γ := [ex 3 (edge 112 0 3),definedAt]
  have h : Seq Γ definedAt := Seq.top.weak
  have r : Seq Γ (iff (edge 112 0 3) (link 0 3)) :=
    (h.first.inst 0 (by decide)).inst 3 (by decide)
  have b : Seq Γ Statement.inductiveAtZero := by
    apply h.second.first.spec.second.mp
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (r.first.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let c := conj (edge Q 0 118) (edge 110 118 3)
    let Δ := c::edge 112 0 3::Γ
    have w : Seq Δ c := Seq.top
    apply Seq.deny w.first.weak
    let n := all 3 (neg (edge Q 0 3))
    have a : Seq (n::Δ) n := Seq.top
    exact a.inst 118 (by decide)
  exact b.intro.intro.proof

private def domainProof : Rule definedAt indices := by
  have h : Seq [definedAt] definedAt := Seq.top
  have d := Seq.pair ((Seq.mp.liftTree forward).mp h) ((Seq.mp.liftTree backward).mp h)
  exact (Seq.gen 0 d (fresh (by decide))).intro.proof

def origin := all 4 (imp (vacuous 4) (conj (edge 112 4 114)
  (all 15 (imp (edge 112 4 15) (eq 15 114)))))

private def startData := conj agree (conj Stage.origin
  (conj (onOrbit g) (conj values (edge 110 g 114))))

private def start : Rule startData origin := by
  let Γ := [vacuous 4,startData]
  have h : Seq Γ startData := Seq.top.weak
  have u : Seq Γ (imp (edge Q 4 g) (atIndex 4 g)) :=
    (h.first.inst 4 (by decide)).inst g (by decide)
  have b := u.mp (h.second.first.spec.mp (Seq.top : Seq Γ (vacuous 4))).first
  have t : Seq Γ (iff (edge 112 4 114) (edge 110 g 114)) := b.inst 114 (by decide)
  have w := t.second.mp h.second.second.second.second
  have c : Seq Γ (iff (edge 112 4 15) (edge 110 g 15)) := b.inst 15 (by decide)
  have e : Seq Γ (imp (edge 110 g 15) (output g 15)) :=
    ((h.second.second.second.first.inst g (by decide)).mp h.second.second.first).inst
      15 (by decide)
  have s : Seq Γ (all 15 (imp (edge 112 4 15) (eq 15 114))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.intro
    let Δ := edge 112 4 15::Γ
    have k : Seq Δ (imp (edge 110 g 114) (eq 15 114)) :=
      (e.weak.mp (c.first.weak.mp Seq.top)).second.inst 114 (by decide)
    exact k.mp h.second.second.second.second.weak
  exact (Seq.gen 4 (Seq.pair w s).intro (fresh (by decide))).intro.proof

private def resources := conj (equation 112) (conj (edge 110 g 114)
  (conj (onOrbit g) (conj (preserve 110) LeftGraph.next)))

private def evidence := conj (edge Q 0 119) (edge 110 119 3)
private def stepData := conj resources (conj (succAt 0 5) evidence)
private def update := all 120 (imp (edge 112 5 120) (mul 3 114 120))

private def step : Rule stepData update := by
  let Γ := [edge 112 5 120,stepData]
  have h : Seq Γ stepData := Seq.top.weak
  have eqn : Seq Γ (iff (edge 112 5 120) (link 5 120)) :=
    (h.first.first.inst 5 (by decide)).inst 120 (by decide)
  have w := eqn.first.mp (Seq.top : Seq Γ (edge 112 5 120))
  have r := h.first.second.second.second
  have e := h.second.second.first
  have a : Seq Γ (imp (edge Q 0 119)
      (all 5 (imp (succAt 0 5) (all 4 (iff (edge Q 5 4) (mul 119 g 4)))))) :=
    r.second.spec.inst 119 (by decide)
  have t : Seq Γ (iff (edge Q 5 118) (mul 119 g 118)) :=
    ((a.mp e).spec.mp h.second.first).inst 118 (by decide)
  have l := (Seq.mp.liftTree hits).spec.spec.mp e
  let i := conj (onOrbit 119) (conj (onOrbit g) (mul 119 g 118))
  have p : Seq Γ (imp i (all 103 (all 104 (all 105
      (imp (conj (edge 110 119 103) (conj (edge 110 g 104) (edge 110 118 105)))
        (mul 103 104 105)))))) :=
    ((r.first.inst 119 (by decide)).inst g (by decide)).inst 118 (by decide)
  have v : Seq Γ (mul 3 114 120) := by
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    let q := conj (edge Q 5 118) (edge 110 118 120)
    let Δ := q::Γ
    have b : Seq Δ q := Seq.top
    have x := p.weak.mp (Seq.pair l.weak
      (Seq.pair h.first.second.second.first.weak (t.first.weak.mp b.first)))
    have d : Seq Δ (imp (conj (edge 110 119 3)
        (conj (edge 110 g 114) (edge 110 118 120))) (mul 3 114 120)) :=
      ((x.inst 3 (by decide)).inst 114 (by decide)).inst 120 (by decide)
    exact d.mp (Seq.pair h.second.second.second.weak (Seq.pair h.first.second.first.weak b.second))
  exact (Seq.gen 120 v.intro (fresh (by decide))).intro.proof

private def transition := conj (edge 112 0 3) (succAt 0 5)
private def nextData := conj resources transition

private def moves : Rule nextData update := by
  have h : Seq [nextData] nextData := Seq.top
  have a : Seq [nextData] (iff (edge 112 0 3) (link 0 3)) :=
    (h.first.first.inst 0 (by decide)).inst 3 (by decide)
  have e : Seq [nextData] (ex 119 evidence) :=
    Alpha.convert (a.first.mp h.second.first) (by decide)
  have d : Seq [nextData] update := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree step).mp
      (Seq.pair h.first.weak (Seq.pair h.second.second.weak Seq.top))
  exact d.intro.proof

private def existsNext : Rule (conj indices transition) (ex 120 (edge 112 5 120)) := by
  let a := conj indices transition
  have h : Seq [a] a := Seq.top
  have n := h.first.spec.second.mp (Seq.witness 3 h.second.first)
  have t : Seq [a] (imp Statement.inductiveAtZero (all 5 (imp (succAt 0 5)
      (Statement.inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have k : Seq [a] (iff (Statement.inductiveAtZero.change 0 5) (ex 3 (edge 112 5 3))) :=
    h.first.inst 5 (by decide)
  have w : Seq [a] (ex 120 (edge 112 5 120)) :=
    Alpha.convert (k.first.mp ((t.mp n).spec.mp h.second.second)) (by decide)
  exact w.intro.proof

private def typing := conj values (conj OrbitClosure.typed resources)

private def typed : Rule typing (imp (edge 112 0 3) (conj (elt 3) (elt 114))) := by
  let Γ := [edge 112 0 3,typing]
  have h : Seq Γ typing := Seq.top.weak
  have a := h.second.second
  have e : Seq Γ (iff (edge 112 0 3) (link 0 3)) :=
    (a.first.inst 0 (by decide)).inst 3 (by decide)
  have b : Seq Γ (ex 119 evidence) :=
    Alpha.convert (e.first.mp (Seq.top : Seq Γ (edge 112 0 3))) (by decide)
  have g' : Seq Γ (imp (edge 110 g 114) (output g 114)) :=
    ((h.first.inst g (by decide)).mp a.second.second.first).inst 114 (by decide)
  have tg : Seq Γ (imp (onOrbit 114) (elt 114)) := h.second.first.inst 114 (by decide)
  have x := tg.mp (g'.mp a.second.first).first
  have t : Seq Γ (imp (onOrbit 3) (elt 3)) := h.second.first.inst 3 (by decide)
  have d : Seq Γ (elt 3) := by
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    let Δ := evidence::Γ
    have w : Seq Δ evidence := Seq.top
    have l := (Seq.mp.liftTree hits).spec.spec.mp w.first
    have u : Seq Δ (imp (edge 110 119 3) (output 119 3)) :=
      (h.first.spec.weak.mp l).inst 3 (by decide)
    exact t.weak.mp (u.mp w.second).first
  exact (Seq.pair d x).intro.intro.proof

def next := all 0 (all 3 (imp (edge 112 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge 112 5 4) (mul 3 114 4)))))))

private def recurrenceInput := conj typing (conj indices Kernel.det)

private def recurse : Rule recurrenceInput next := by
  let Γ := [succAt 0 5,edge 112 0 3,recurrenceInput]
  have h : Seq Γ recurrenceInput := Seq.top.weak.weak
  have p : Seq Γ transition := Seq.pair Seq.top.weak Seq.top
  have m := (Seq.mp.liftTree moves).mp (Seq.pair h.first.second.second p)
  have r := (Seq.mp.liftTree existsNext).mp (Seq.pair h.second.first p)
  have t := ((Seq.mp.liftTree typed).mp h.first).mp p.first
  have d : Seq Γ (imp (mul 3 114 120) (imp (mul 3 114 4) (eq 120 4))) :=
    ((((h.second.second.inst 3 (by decide)).inst 114 (by decide)).mp t).inst
      120 (by decide)).inst 4 (by decide)
  have f : Seq Γ (imp (edge 112 5 4) (mul 3 114 4)) := m.inst 4 (by decide)
  have b : Seq Γ (imp (mul 3 114 4) (edge 112 5 4)) := by
    apply Seq.intro
    apply Seq.obtainEx r.weak _ (fresh (by decide)) (by decide)
    let Δ := edge 112 5 120::mul 3 114 4::Γ
    have v : Seq Δ (edge 112 5 120) := Seq.top
    have q := (d.weak.weak.mp (m.spec.weak.weak.mp v)).mp
      (Seq.top.weak : Seq Δ (mul 3 114 4))
    exact eqMove q v (by decide)
  have u := Seq.gen 4 (Seq.pair f b) (fresh (by decide))
  have v := Seq.gen 5 u.intro (fresh (by decide))
  have w := Seq.gen 3 v.intro (fresh (by decide))
  exact (Seq.gen 0 w (fresh (by decide))).intro.proof

def input := conj Reduction.data (conj (endo 110)
  (conj (edge 110 g 114) (equation 112)))

def inCarrier := all 0 (all 3 (imp (edge 112 0 3) (elt 3)))

private def rangeProof : Rule typing inCarrier := by
  have h : Seq [typing] typing := Seq.top
  have s := (Seq.mp.liftTree typed).mp h
  have b : Seq [edge 112 0 3,typing] (elt 3) := (s.weak.mp Seq.top).first
  have m := Seq.gen 3 b.intro (fresh (by decide))
  exact (Seq.gen 0 m (fresh (by decide))).intro.proof

def result := conj (elt 114) (conj indices (conj origin (conj next inCarrier)))

def derive : Rule input result := by
  have h : Seq [input] input := Seq.top
  have d := h.first
  have u := h.second.first
  have e := h.second.second.first
  have a := h.second.second.second
  have powers := d.second.second.second.first
  have t := (Seq.mp.liftTree OrbitClosure.range).mp d
  have l := (Seq.mp.liftTree LeftGraph.derive).mp d
  have k := (Seq.mp.liftTree Kernel.functional).mp d.second.first.second.first
  have b := (Seq.mp.liftTree OrbitClosure.generator).mp d
  have v := (Seq.mp.liftTree unique).mp u.first
  have x : Seq [input] (imp (edge 110 g 114) (output g 114)) :=
    ((v.inst g (by decide)).mp b).inst 114 (by decide)
  have y : Seq [input] (imp (onOrbit 114) (elt 114)) := t.inst 114 (by decide)
  have j := y.mp (x.mp e).first
  have m := (Seq.mp.liftTree compare).mp (Seq.pair a l.second.second.first)
  have r := (Seq.mp.liftTree domainProof).mp (Seq.pair a (Seq.pair powers.second.first u.first))
  have z := (Seq.mp.liftTree start).mp (Seq.pair m
    (Seq.pair powers.first.second.second (Seq.pair b (Seq.pair v e))))
  have o : Seq [input] resources := Seq.pair a (Seq.pair e
    (Seq.pair b (Seq.pair u.second.second l.second.second.second)))
  have w := (Seq.mp.liftTree recurse).mp
    (Seq.pair (Seq.pair v (Seq.pair t o)) (Seq.pair r k))
  have f := (Seq.mp.liftTree rangeProof).mp (Seq.pair v (Seq.pair t o))
  exact (Seq.pair j (Seq.pair r (Seq.pair z (Seq.pair w f)))).intro.proof

#check derive
#print axioms derive

end LTF.UP1.ImagePowers
