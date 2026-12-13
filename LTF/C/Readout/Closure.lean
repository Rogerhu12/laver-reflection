import LTF.C.Readout.Orbit

/-!
# Closure of the orbit under multiplication, in pure ZF

For fixed x on the orbit, induct on the positive power y. At the successor
the product x*(y*g) is (x*y)*(x*g). Both factors on the right are now on
the orbit. To take their product use the outer induction on the carrier,
whose hypothesis at x gives the row property for x*y. Thus neither an
inverse enumeration of the powers nor a bound on return times is needed.
-/
namespace LTF.C.Hilbert.Readout.OrbitClosure
open Formula
open Statement (inductiveAtZero)
open Descent (edge I)
open Stage (elt g mul)
open Orbit (Q)

def hit (x : Nat) := ex 13 (edge Q 13 x)
def typed := all 41 (imp (hit 41) (elt 41))
def jump := all 41 (all 43 (imp (hit 41) (imp (mul 41 g 43) (hit 43))))
def closed := all 41 (all 42 (all 43
  (imp (hit 41) (imp (hit 42) (imp (mul 41 42 43) (hit 43))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def range : Tree (imp Reduction.data typed) := by
  have u : Seq [Reduction.data] LeftGraph.laws := (Seq.mp.liftTree LeftGraph.derive).mp Seq.top
  have t : Seq [Reduction.data] (imp (edge Q 13 41) (elt 41)) :=
    (u.second.first.inst 13 (by decide)).inst 41 (by decide)
  have s : Seq [Reduction.data] typed := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.obtainEx Seq.top (t.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact s.intro.proof

def natural : Tree (imp Orbit.indices
    (all 41 (imp (edge Q 13 41) (inductiveAtZero.change 0 13)))) := by
  let Γ := [edge Q 13 41,Orbit.indices]
  have i : Seq Γ Orbit.indices := Seq.top.weak
  have t : Seq Γ (iff (inductiveAtZero.change 0 13) (ex 3 (edge Q 13 3))) :=
    i.inst 13 (by decide)
  have e : Seq Γ (edge Q 13 41) := Seq.top
  have d : Seq Γ (ex 3 (edge Q 13 3)) := by
    apply Seq.deny e.weak
    have n : Seq (all 3 (neg (edge Q 13 3))::Γ) (all 3 (neg (edge Q 13 3))) := Seq.top
    exact n.inst 41 (by decide)
  exact (Seq.gen 41 (t.second.mp d).intro (fresh (by decide))).intro.proof

/-- Right multiplication by g stays on the orbit. -/
def advance : Tree (imp Reduction.data jump) := by
  let Γ := [edge Q 13 41,mul 41 g 43,hit 41,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak
  have e : Seq Γ (edge Q 13 41) := Seq.top
  have p := d.second.second.second.first
  have n := ((Seq.mp.liftTree natural).mp p.second.first).spec.mp e
  have w : Seq Γ (imp (inductiveAtZero.change 0 13) (ex 5 (succAt 13 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 13 (by decide)
  have l := (Seq.mp.liftTree LeftGraph.derive).mp d
  have r : Seq Γ (imp (edge Q 13 41)
      (all 5 (imp (succAt 13 5) (all 4 (iff (edge Q 5 4) (mul 41 g 4)))))) :=
    (l.second.second.second.inst 13 (by decide)).inst 41 (by decide)
  have v : Seq Γ (hit 43) := by
    apply Seq.obtainEx (w.mp n) _ (fresh (by decide)) (by decide)
    let Δ := succAt 13 5::Γ
    have a : Seq Δ (iff (edge Q 5 43) (mul 41 g 43)) :=
      ((r.mp e).spec.weak.mp Seq.top).inst 43 (by decide)
    have z := a.second.mp (Seq.top.weak.weak : Seq Δ (mul 41 g 43))
    apply Seq.deny z.weak
    have k : Seq (all 13 (neg (edge Q 13 43))::Δ) (all 13 (neg (edge Q 13 43))) := Seq.top
    exact k.inst 5 (by decide)
  have j : Seq [Reduction.data] jump := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.obtainEx Seq.top.weak v (fresh (by decide)) (by decide)
  exact j.intro.proof

private def initial := all 4 (imp (vacuous 4) (all 42 (imp (edge Q 4 42) (eq 42 g))))
private def old := conj (edge Q 4 3) (conj (elt 3) (mul 3 g 42))
private def previous := all 4 (imp (inductiveAtZero.change 0 4)
  (all 5 (imp (succAt 4 5) (all 42 (imp (edge Q 5 42) (ex 3 old))))))

private def start : Tree (imp Stage.origin initial) := by
  have h : Seq [Stage.origin] Stage.origin := Seq.top
  have a : Seq [Stage.origin] initial := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 42 _ (fresh (by decide))
    exact (h.spec.weak.mp Seq.top).second.first.inst 42 (by decide)
  exact a.intro.proof

private def back : Tree (imp LeftGraph.laws previous) := by
  let n := inductiveAtZero.change 0 4
  let Γ := [edge Q 5 42,succAt 4 5,n,LeftGraph.laws]
  have h : Seq Γ LeftGraph.laws := Seq.top.weak.weak.weak
  have m : Seq Γ (imp n (LeftGraph.fiber 4)) := h.first.inst 4 (by decide)
  have r : Seq Γ (imp (edge Q 4 3)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))) :=
    (h.second.second.second.inst 4 (by decide)).spec
  have k : Seq Γ (ex 3 old) := by
    apply Seq.obtainEx (m.mp Seq.top.weak.weak) _ (fresh (by decide)) (by decide)
    let Δ := LeftGraph.value 4 3::Γ
    have v : Seq Δ (LeftGraph.value 4 3) := Seq.top
    have f : Seq Δ (iff (edge Q 5 42) (mul 3 g 42)) :=
      ((r.weak.mp v.second.first).spec.mp Seq.top.weak.weak).inst 42 (by decide)
    exact Seq.witness 3 (Seq.pair v.second.first (Seq.pair v.first (f.first.mp Seq.top.weak)))
  have p : Seq [LeftGraph.laws] previous := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 42 _ (fresh (by decide))
    exact k.intro
  exact p.intro.proof

private def row (x : Nat) := all 42 (all 43 (imp (hit 42) (imp (mul x 42 43) (hit 43))))
private def good (x : Nat) := imp (hit x) (row x)
private def smaller (x y z : Nat) := conj (mul x y z) (good z)
private def forward (x : Nat) := all 14 (imp (elt 14) (ex 15 (smaller x 14 15)))
private def trial (i : Nat) := all 42 (all 43
  (imp (edge Q i 42) (imp (mul 41 42 43) (hit 43))))

private def algebra := conj (elt g) (conj Stage.ld
  (conj Distribution.inhabited (conj typed jump)))
private def rules := conj algebra (conj initial (conj previous Orbit.indices))
private def localRules := conj rules (conj (forward 41) (hit 41))

private def zero : Seq [localRules] (Induction.base (trial 0)) := by
  change Seq [localRules] (all 4 (imp (vacuous 4) (trial 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 42 _ (fresh (by decide))
  apply Seq.gen 43 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Γ := [mul 41 42 43,edge Q 4 42,vacuous 4,localRules]
  have h : Seq Γ localRules := Seq.top.weak.weak.weak
  have a := (h.first.second.first.spec.mp Seq.top.weak.weak).spec.mp Seq.top.weak
  have b : Seq Γ (mul 41 42 43) := Seq.top
  exact (h.first.first.second.second.second.second.spec.spec.mp h.second.second).mp
    (eqMove a b (by decide))

private def tri := conj (mul 41 3 15) (conj (mul 41 g 48) (mul 3 g 42))
private def propagate : Tree (imp Stage.ld (imp (conj (elt 41) (conj (elt 3) (elt g)))
    (imp tri (imp (mul 41 42 43) (mul 15 48 43))))) := by
  have h : Seq [Stage.ld] Stage.ld := Seq.top
  let p := conj (elt 41) (conj (elt 3) (elt g))
  have u : Seq [Stage.ld] (imp p
      (all 44 (all 45 (all 46 (imp
        (conj (mul 41 3 44) (conj (mul 41 g 45) (mul 3 g 46)))
        (all 47 (imp (mul 41 46 47) (mul 44 45 47)))))))) :=
    (h.spec.inst 3 (by decide)).inst g (by decide)
  have k : Seq [p,Stage.ld] (imp tri (all 47 (imp (mul 41 42 47) (mul 15 48 47)))) :=
    (((u.weak.mp Seq.top).inst 15 (by decide)).inst 48 (by decide)).inst 42 (by decide)
  have d : Seq [tri,p,Stage.ld] (imp (mul 41 42 43) (mul 15 48 43)) :=
    (k.weak.mp Seq.top).inst 43 (by decide)
  exact d.intro.intro.intro.proof

private def params := conj algebra (conj (forward 41) (hit 41))
private def stepCtx := [old,mul 41 42 43,trial 4,params]

private def multiply : Seq stepCtx (hit 43) := by
  have o : Seq stepCtx old := Seq.top
  have h : Seq stepCtx params := Seq.top.weak.weak.weak
  have t : Seq stepCtx (trial 4) := Seq.top.weak.weak
  have xt := h.first.second.second.second.first.spec.mp h.second.second
  have y : Seq stepCtx (imp (elt 3) (ex 15 (smaller 41 3 15))) :=
    h.second.first.inst 3 (by decide)
  have c : Seq stepCtx (imp (conj (elt 41) (elt g)) (ex 48 (mul 41 g 48))) :=
    h.first.second.second.first.spec.inst g (by decide)
  have k : Seq stepCtx (imp (edge Q 4 3) (imp (mul 41 3 15) (hit 15))) :=
    (t.inst 3 (by decide)).inst 15 (by decide)
  have a : Seq stepCtx (imp (mul 41 g 48) (hit 48)) :=
    (h.first.second.second.second.second.spec.inst 48 (by decide)).mp h.second.second
  have d := ((Seq.mp.liftTree propagate).mp h.first.second.first).mp
    (Seq.pair xt (Seq.pair o.second.first h.first.first))
  apply Seq.obtainEx (y.mp o.second.first) _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx (c.mp (Seq.pair xt h.first.first)).weak _ (fresh (by decide)) (by decide)
  let Δ := mul 41 g 48::smaller 41 3 15::stepCtx
  have b : Seq Δ (smaller 41 3 15) := Seq.top.weak
  have v : Seq Δ (mul 41 g 48) := Seq.top
  have l := b.second.mp ((k.mp o.first).weak.weak.mp b.first)
  have r : Seq Δ (imp (hit 48) (imp (mul 15 48 43) (hit 43))) :=
    (l.inst 48 (by decide)).spec
  have z := (d.weak.weak.mp (Seq.pair b.first (Seq.pair v o.second.second.weak.weak))).mp
    Seq.top.weak.weak.weak
  exact (r.mp (a.weak.weak.mp v)).mp z

private def step : Seq [localRules] (Induction.onNaturals (trial 0)) := by
  let n := inductiveAtZero.change 0 4
  change Seq [localRules] (all 4 (imp n (imp (trial 4)
    (all 5 (imp (succAt 4 5) (trial 5))))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 42 _ (fresh (by decide))
  apply Seq.gen 43 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Γ := [mul 41 42 43,edge Q 5 42,succAt 4 5,trial 4,n,localRules]
  have h : Seq Γ localRules := Seq.top.weak.weak.weak.weak.weak
  have p : Seq Γ params := Seq.pair h.first.first h.second
  have r := ((h.first.second.second.first.spec.mp Seq.top.weak.weak.weak.weak).spec.mp
    Seq.top.weak.weak).spec.mp Seq.top.weak
  have m := (((Seq.mp.liftTree multiply.proof).mp p).mp Seq.top.weak.weak.weak).mp Seq.top
  exact Seq.obtainEx r (m.weak.mp Seq.top) (fresh (by decide)) (by decide)

private def rowAt : Seq [localRules] (row 41) := by
  have i := Induction.guardedProof (trial 0)
    ⟨by decide,by decide,by decide,by decide⟩
  have t := ((Seq.mp.liftTree i).mp zero).mp step
  have h : Seq [localRules] localRules := Seq.top
  have q : Seq [localRules] (imp (inductiveAtZero.change 0 13) (trial 13)) :=
    t.inst 13 (by decide)
  have a : Seq [localRules] (imp (edge Q 13 42) (inductiveAtZero.change 0 13)) :=
    ((Seq.mp.liftTree natural).mp h.first.second.second.second).inst 42 (by decide)
  apply Seq.gen 42 _ (fresh (by decide))
  apply Seq.gen 43 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact (q.weak.weak.mp (a.weak.weak.mp Seq.top)).spec.spec.mp Seq.top

private def advanceRow : Tree (imp rules (all 41 (imp (forward 41) (good 41)))) := by
  let Γ := [hit 41,forward 41,rules]
  have a : Seq Γ localRules := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have q := (Seq.mp.liftTree rowAt.intro.proof).mp a
  exact (Seq.gen 41 q.intro.intro (fresh (by decide))).intro.proof

private def unitData := conj (elt I) (conj Stage.total (conj Stage.units typed))
private def output := conj (elt 43) (conj (mul I 42 43)
  (all 44 (imp (mul I 42 44) (eq 43 44))))

private def unitRow : Tree (imp unitData (good I)) := by
  let Γ := [mul I 42 45,hit 42,unitData]
  have h : Seq Γ unitData := Seq.top.weak.weak
  have y : Seq Γ (hit 42) := Seq.top.weak
  have a : Seq Γ (imp (hit 42) (elt 42)) := h.second.second.second.inst 42 (by decide)
  have b : Seq Γ (imp (elt 42) (conj (mul I 42 42) (mul 42 I I))) :=
    h.second.second.first.inst 42 (by decide)
  have t : Seq Γ (imp (conj (elt I) (elt 42)) (ex 43 output)) :=
    (h.second.first.inst I (by decide)).spec
  have v : Seq Γ (hit 45) := by
    apply Seq.obtainEx (t.mp (Seq.pair h.first (a.mp y))) _ (fresh (by decide)) (by decide)
    let Δ := output::Γ
    have o : Seq Δ output := Seq.top
    have p : Seq Δ (imp (mul I 42 42) (eq 43 42)) := o.second.second.inst 42 (by decide)
    have q : Seq Δ (imp (mul I 42 45) (eq 43 45)) := o.second.second.inst 45 (by decide)
    have e : Seq Δ (eq 42 45) :=
      eqMove (p.mp (b.mp (a.mp y)).first.weak) (q.mp Seq.top.weak) rfl
    exact eqMove e y.weak (by decide)
  have r : Seq [unitData] (row I) := by
    apply Seq.gen 42 _ (fresh (by decide))
    have u := Seq.gen 45 v.intro.intro (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    exact u.inst 43 (by decide)
  have k : Seq [unitData] (good I) := r.weak.intro
  exact k.intro.proof

private def goodSet := (good 0).subset
private def member (x : Nat) := mem x goodSet
private def cut := all 0 (iff (member 0) (conj (elt 0) (good 0)))

private def separate : Tree (ex goodSet cut) := by
  let p := good 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (d.inst Stage.carrier (by decide)).proof

private def witness (y : Nat) := conj (mul 3 y 4) (conj (elt 4) (member 4))
private def successors := all 41 (imp (elt 41) (ex 4 (witness 41)))
private def increment := all 3 (imp (elt 3) (imp successors (member 3)))
private def full := all 3 (imp (elt 3) (member 3))

private def nextRow : Tree (imp cut (imp successors (forward 3))) := by
  let Γ := [successors,cut]
  have s : Seq Γ successors := Seq.top
  have d : Seq Γ cut := Seq.top.weak
  have t : Seq Γ (imp (elt 14) (ex 4 (witness 14))) := s.inst 14 (by decide)
  have a : Seq Γ (iff (member 4) (conj (elt 4) (good 4))) := d.inst 4 (by decide)
  have r : Seq Γ (forward 3) := by
    apply Seq.gen 14 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (t.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let Δ := witness 14::elt 14::Γ
    have v : Seq Δ (witness 14) := Seq.top
    have m : Seq Δ (smaller 3 14 4) := Seq.pair v.first
      (a.first.weak.weak.mp v.second.second).second
    apply Seq.deny m.weak
    have z : Seq (all 15 (neg (smaller 3 14 15))::Δ) (all 15 (neg (smaller 3 14 15))) :=
      Seq.top
    exact z.inst 4 (by decide)
  exact r.intro.intro.proof

private def allRows := all 41 (imp (forward 41) (good 41))
private def inductionInput := conj HeightInduction.inductionOnSets
  (conj (elt I) (conj (good I) (conj allRows typed)))

private def progressive : Seq [cut,inductionInput] increment := by
  let Γ := [cut,inductionInput]
  have d : Seq Γ cut := Seq.top
  have b : Seq Γ inductionInput := Seq.top.weak
  have r : Seq Γ (imp (forward 3) (good 3)) :=
    b.second.second.second.first.inst 3 (by decide)
  have a : Seq Γ (iff (member 3) (conj (elt 3) (good 3))) := d.inst 3 (by decide)
  have n := (Seq.mp.liftTree nextRow).mp d
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  exact a.second.weak.weak.mp
    (Seq.pair Seq.top.weak (r.weak.weak.mp (n.weak.weak.mp Seq.top)))

private def finish : Tree (imp inductionInput closed) := by
  let Γ := [cut,inductionInput]
  have d : Seq Γ cut := Seq.top
  have b : Seq Γ inductionInput := Seq.top.weak
  have u : Seq Γ (iff (member I) (conj (elt I) (good I))) := d.inst I (by decide)
  have i := u.second.mp (Seq.pair b.second.first b.second.second.first)
  have p : Seq Γ (imp (member I) (imp increment full)) := b.first.inst goodSet (by decide)
  have m : Seq Γ (imp (elt 41) (member 41)) := ((p.mp i).mp progressive).inst 41 (by decide)
  have a : Seq Γ (iff (member 41) (conj (elt 41) (good 41))) := d.inst 41 (by decide)
  have f : Seq Γ closed := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.intro
    have x := b.second.second.second.second.spec.weak.mp (Seq.top : Seq (hit 41::Γ) (hit 41))
    exact ((a.first.weak.mp (m.weak.mp x)).second.mp Seq.top).spec.spec
  exact (Seq.obtainEx (Seq.mp.liftTree separate) f (fresh (by decide)) (by decide)).intro.proof

def derive : Tree (imp Reduction.data closed) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have c := h.second.first
  have p := h.second.second.second.first
  have r := (Seq.mp.liftTree range).mp h
  have j := (Seq.mp.liftTree advance).mp h
  have i := ((Seq.mp.liftTree Distribution.outputs).mp c.second.first).first
  have a : Seq [Reduction.data] algebra := Seq.pair c.first.second
    (Seq.pair c.second.second.second (Seq.pair i (Seq.pair r j)))
  have o := (Seq.mp.liftTree start).mp p.first.second.second
  have t := (Seq.mp.liftTree back).mp ((Seq.mp.liftTree LeftGraph.derive).mp h)
  have k := (Seq.mp.liftTree advanceRow).mp (Seq.pair a (Seq.pair o (Seq.pair t p.second.first)))
  have v := (Seq.mp.liftTree unitRow).mp (Seq.pair c.first.first
    (Seq.pair c.second.first (Seq.pair c.second.second.first r)))
  have d : Seq [Reduction.data] inductionInput := Seq.pair h.second.second.first
    (Seq.pair c.first.first (Seq.pair v (Seq.pair k r)))
  exact ((Seq.mp.liftTree finish).mp d).intro.proof

private def seed : Tree (imp Stage.origin (hit g)) := by
  have o : Seq [Stage.origin] Stage.origin := Seq.top
  have z : Seq [Stage.origin] (ex 0 (vacuous 0)) := Seq.ax .empty
  have r : Seq [Stage.origin] (hit g) := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    let Γ := [vacuous 0,Stage.origin]
    have k : Seq Γ (edge Q 0 g) := ((o.inst 0 (by decide)).weak.mp
      (Seq.top : Seq Γ (vacuous 0))).first
    apply Seq.deny k.weak
    exact (Seq.top : Seq (all 13 (neg (edge Q 13 g))::Γ)
      (all 13 (neg (edge Q 13 g)))).inst 0 (by decide)
  exact r.intro.proof

def generator : Tree (imp Reduction.data (hit g)) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  exact ((Seq.mp.liftTree seed).mp h.second.second.second.first.first.second.second).intro.proof

end LTF.C.Hilbert.Readout.OrbitClosure
