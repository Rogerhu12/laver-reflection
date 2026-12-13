import LTF.C.Readout.Closure

/-!
# The return index bounds the entire nonunit orbit

This argument does not use the minimality of the return. An occurrence at
the endpoint must be the unit. A transition out of the unit restarts at g,
and any other transition can be read at a successor of the earlier index.
All indices and all inductions are in the object language.
-/
namespace LTF.C.Hilbert.Readout.OrbitCover
open Formula
open Statement (inductiveAtZero)
open Descent (edge I)
open Orbit (Q)
open Stage (g mul)
open OrbitClosure (hit)

def inside (x : Nat) := ex 16 (conj (mem 16 1) (edge Q 16 x))
def cover := all 60 (imp (hit 60) (imp (neg (eq 60 I)) (inside 60)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def le (x n : Nat) := imp (neg (mem x n)) (eq x n)
def bottom (n : Nat) := all 8 (imp (vacuous 8) (le 8 n))
def rise (n : Nat) := all 16 (all 8
  (imp (mem 16 n) (imp (succAt 16 8) (le 8 n))))
def interval (n : Nat) := conj (bottom n) (rise n)

private def start : Tree (Induction.base (interval 0)) := by
  change Tree (all 4 (imp (vacuous 4) (interval 4)))
  have b : Seq [vacuous 4] (bottom 4) := by
    apply Seq.gen 8 _ (fresh (by decide))
    apply Seq.intro
    have z : Seq [vacuous 8,vacuous 4] (eq 8 4) :=
      ((Seq.mp.liftTree emptyUnique).mp Seq.top).mp Seq.top.weak
    exact z.weak.intro
  have r : Seq [vacuous 4] (rise 4) := by
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.gen 8 _ (fresh (by decide))
    apply Seq.intro
    have z : Seq [vacuous 4] (neg (mem 16 4)) :=
      (Seq.top : Seq [vacuous 4] (vacuous 4)).inst 16 (by decide)
    exact Seq.boom Seq.top z.weak
  exact Tree.generalize 4 (Seq.pair b r).intro.proof

private def intervalCtx := [succAt 4 5,interval 4]
private def increment : Seq intervalCtx (rise 5) := by
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.gen 8 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.intro
  let Γ := neg (mem 8 5)::succAt 16 8::mem 16 5::intervalCtx
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have t : Seq Γ (succAt 16 8) := Seq.top.weak
  have h : Seq Γ (interval 4) := Seq.top.weak.weak.weak.weak
  have a : Seq Γ (iff (mem 16 5) (le 16 4)) := s.inst 16 (by decide)
  have b : Seq Γ (iff (mem 8 5) (le 8 4)) := s.inst 8 (by decide)
  have d : Seq Γ (neg (mem 16 4)) :=
    Seq.deny (b.second.weak.mp ((h.second.spec.spec.weak.mp Seq.top).mp t.weak)) Seq.top.weak
  have e := (a.first.mp Seq.top.weak.weak).mp d
  have u : Seq Γ (succAt 4 8) := eqMove e t (by decide)
  exact ((Seq.mp.liftTree succUnique).mp u).mp s

private def step : Tree (Induction.step (interval 0)) := by
  have h : Seq intervalCtx (interval 4) := Seq.top.weak
  have s : Seq intervalCtx (succAt 4 5) := Seq.top
  have a : Seq intervalCtx (iff (mem 8 5) (le 8 4)) := s.inst 8 (by decide)
  have b : Seq intervalCtx (bottom 5) := by
    apply Seq.gen 8 _ (fresh (by decide))
    apply Seq.intro
    have z : Seq (vacuous 8::intervalCtx) (mem 8 5) :=
      a.second.weak.mp (h.first.spec.weak.mp Seq.top)
    exact Seq.intro (Seq.boom z.weak Seq.top)
  have v := Seq.gen 5 (Seq.pair b increment).intro (fresh (by decide))
  exact Tree.generalize 4 v.intro.proof

/-- In every natural interval, the zero index is at most the endpoint
and the successor of any member is at most the endpoint. -/
def bounds : Tree (Induction.result (interval 0)) :=
  Induction.rule ⟨by decide,by decide,by decide,by decide,by decide⟩ start step

private def test (i : Nat) := all 60 (imp (edge Q i 60)
  (imp (neg (eq 60 I)) (inside 60)))
private def guarded := all 14 (imp (le 14 1) (test 14))

private def shorten : Tree (imp LeftGraph.single (imp (edge Q 1 I) guarded)) := by
  let Γ := [neg (eq 60 I),edge Q 14 60,le 14 1,edge Q 1 I,LeftGraph.single]
  have u : Seq Γ LeftGraph.single := Seq.top.weak.weak.weak.weak
  have v : Seq Γ (edge Q 14 60) := Seq.top.weak
  have b : Seq Γ (le 14 1) := Seq.top.weak.weak
  have q : Seq Γ (imp (edge Q 1 60) (imp (edge Q 1 I) (eq 60 I))) :=
    ((u.inst 1 (by decide)).inst 60 (by decide)).inst I (by decide)
  have m : Seq Γ (mem 14 1) := by
    have z : Seq (neg (mem 14 1)::Γ) (edge Q 1 60) :=
      eqMove (b.weak.mp Seq.top) v.weak (by decide)
    exact Seq.raa ((q.weak.mp z).mp Seq.top.weak.weak.weak.weak) Seq.top.weak
  have f : Seq Γ (inside 60) := by
    apply Seq.deny (Seq.pair m v).weak
    let k := all 16 (neg (conj (mem 16 1) (edge Q 16 60)))
    exact (Seq.top : Seq (k::Γ) k).inst 14 (by decide)
  have r := Seq.gen 60 f.intro.intro (fresh (by decide))
  exact (Seq.gen 14 r.intro (fresh (by decide))).intro.intro.proof

private def transfer := all 3 (all 60 (imp (inside 3)
  (imp (mul 3 g 60) (imp (neg (eq 60 I)) (inside 60)))))
private def transferData := conj Orbit.indices (conj LeftGraph.next (conj (rise 1) guarded))
private def entry := conj (mem 16 1) (edge Q 16 3)
private def args := [neg (eq 60 I),mul 3 g 60,inside 3,transferData]

private def move : Tree (imp transferData transfer) := by
  let Γ := entry::args
  have h : Seq Γ transferData := Seq.top.weak.weak.weak.weak
  have a : Seq Γ entry := Seq.top
  have d : Seq Γ (iff (inductiveAtZero.change 0 16) (ex 3 (edge Q 16 3))) :=
    h.first.inst 16 (by decide)
  have k : Seq Γ (imp (inductiveAtZero.change 0 16) (ex 5 (succAt 16 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 16 (by decide)
  have s : Seq Γ (imp (edge Q 16 3)
      (all 5 (imp (succAt 16 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))) :=
    (h.second.first.inst 16 (by decide)).spec
  have t : Seq Γ (imp (mem 16 1) (imp (succAt 16 5) (le 5 1))) :=
    h.second.second.first.spec.inst 5 (by decide)
  have f : Seq Γ (imp (le 5 1) (test 5)) := h.second.second.second.inst 5 (by decide)
  have r : Seq Γ (inside 60) := by
    apply Seq.obtainEx (k.mp (d.second.mp (Seq.witness 3 a.second))) _
      (fresh (by decide)) (by decide)
    let Δ := succAt 16 5::Γ
    have z : Seq Δ (iff (edge Q 5 60) (mul 3 g 60)) :=
      ((s.mp a.second).spec.weak.mp Seq.top).inst 60 (by decide)
    have p := f.weak.mp ((t.mp a.first).weak.mp Seq.top)
    exact (p.spec.mp (z.second.mp Seq.top.weak.weak.weak)).mp Seq.top.weak.weak
  have u : Seq [transferData] transfer := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.intro
    exact Seq.obtainEx Seq.top.weak.weak r (fresh (by decide)) (by decide)
  exact u.intro.proof

private def base : Tree (imp (bottom 1) (imp guarded (Induction.base (test 0)))) := by
  let Γ := [guarded,bottom 1]
  have b : Seq Γ (imp (vacuous 4) (le 4 1)) :=
    (Seq.top.weak : Seq Γ (bottom 1)).inst 4 (by decide)
  have f : Seq Γ (imp (le 4 1) (test 4)) := (Seq.top : Seq Γ guarded).inst 4 (by decide)
  have v : Seq Γ (Induction.base (test 0)) :=
    Seq.gen 4 (Seq.intro (f.weak.mp (b.weak.mp Seq.top))) (fresh (by decide))
  exact v.intro.intro.proof

private def restart := all 60 (imp (eq g 60) (imp (neg (eq 60 I)) (inside 60)))
private def reset : Tree (imp Stage.origin (imp (Induction.base (test 0)) restart)) := by
  let Γ := [Induction.base (test 0),Stage.origin]
  have b : Seq Γ (imp (vacuous 0) (test 0)) :=
    (Seq.top : Seq Γ (Induction.base (test 0))).inst 0 (by decide)
  have o : Seq Γ Stage.origin := Seq.top.weak
  have z : Seq Γ (ex 0 (vacuous 0)) := Seq.ax .empty
  have d : Seq Γ restart := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    let Δ := vacuous 0::Γ
    have a : Seq Δ (edge Q 0 g) :=
      ((o.inst 0 (by decide)).weak.mp (Seq.top : Seq Δ (vacuous 0))).first
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    have e : Seq (eq g 60::Δ) (eq g 60) := Seq.top
    exact (b.weak.mp Seq.top).spec.weak.mp (eqMove e a.weak (by decide))
  exact d.intro.intro.proof

private def stepData := conj LeftGraph.laws (conj (mul I g g) (conj restart transfer))
private def ctx := [neg (eq 60 I),edge Q 5 60,succAt 4 5,test 4,edge Q 4 3,stepData]

/-- If a successor had no earlier occurrence, its predecessor
would have to be the unit. The next entry would then be g itself. -/
private def after : Seq ctx (inside 60) := by
  have h : Seq ctx stepData := Seq.top.weak.weak.weak.weak.weak
  have e : Seq ctx (edge Q 4 3) := Seq.top.weak.weak.weak.weak
  have t : Seq ctx (test 4) := Seq.top.weak.weak.weak
  have s : Seq ctx (succAt 4 5) := Seq.top.weak.weak
  have v : Seq ctx (edge Q 5 60) := Seq.top.weak
  have n : Seq ctx (neg (eq 60 I)) := Seq.top
  have a : Seq ctx (imp (edge Q 4 3)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))) :=
    (h.first.second.second.second.inst 4 (by decide)).spec
  have f : Seq ctx (iff (edge Q 5 60) (mul 3 g 60)) :=
    ((a.mp e).spec.mp s).inst 60 (by decide)
  have i : Seq ctx (imp (edge Q 4 3) (imp (neg (eq 3 I)) (inside 3))) :=
    t.inst 3 (by decide)
  have r : Seq ctx (imp (edge Q 4 I)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul I g 4)))))) :=
    (h.first.second.second.second.inst 4 (by decide)).inst I (by decide)
  have q : Seq ctx (imp (edge Q 5 g) (imp (edge Q 5 60) (eq g 60))) :=
    ((h.first.second.second.first.inst 5 (by decide)).inst g (by decide)).inst 60 (by decide)
  let Δ := neg (inside 60)::ctx
  have u : Seq Δ (eq 3 I) := by
    have k := h.second.second.second.spec.spec
    have z : Seq (neg (eq 3 I)::Δ) (inside 3) := (i.mp e).weak.weak.mp Seq.top
    exact Seq.raa (((k.weak.weak.mp z).mp (f.first.mp v).weak.weak).mp n.weak.weak) Seq.top.weak
  have w : Seq Δ (edge Q 4 I) := eqMove u e.weak (by decide)
  have b : Seq Δ (iff (edge Q 5 g) (mul I g g)) :=
    ((r.weak.mp w).spec.mp s.weak).inst g (by decide)
  have l := (q.weak.mp (b.second.mp h.second.first.weak)).mp v.weak
  exact Seq.raa ((h.second.second.first.spec.weak.mp l).mp n.weak) Seq.top

private def successor : Tree (imp stepData (Induction.onNaturals (test 0))) := by
  let n := inductiveAtZero.change 0 4
  let Γ := [neg (eq 60 I),edge Q 5 60,succAt 4 5,test 4,n,stepData]
  have d : Seq Γ stepData := Seq.top.weak.weak.weak.weak.weak
  have a : Seq Γ (imp n (LeftGraph.fiber 4)) := d.first.first.inst 4 (by decide)
  have r : Seq Γ (inside 60) := by
    apply Seq.obtainEx (a.mp Seq.top.weak.weak.weak.weak) _ (fresh (by decide)) (by decide)
    let Δ := LeftGraph.value 4 3::Γ
    have p : Seq Δ (LeftGraph.value 4 3) := Seq.top
    have k := ((Seq.mp.liftTree after.proof).mp d.weak).mp p.second.first
    exact (((k.mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak.weak).mp
      Seq.top.weak.weak).mp Seq.top.weak
  have z : Seq [stepData] (Induction.onNaturals (test 0)) := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 60 _ (fresh (by decide))
    exact r.intro.intro
  exact z.intro.proof

private def finish : Tree (imp Orbit.indices (imp (Induction.result (test 0)) cover)) := by
  let Γ := [Induction.result (test 0),Orbit.indices]
  have i : Seq Γ Orbit.indices := Seq.top.weak
  have a : Seq Γ (imp (edge Q 13 60) (inductiveAtZero.change 0 13)) :=
    ((Seq.mp.liftTree OrbitClosure.natural).mp i).inst 60 (by decide)
  have b : Seq Γ (imp (inductiveAtZero.change 0 13) (test 13)) :=
    (Seq.top : Seq Γ (Induction.result (test 0))).inst 13 (by decide)
  have r : Seq Γ cover := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact (b.weak.weak.mp (a.weak.weak.mp Seq.top)).spec.mp Seq.top
  exact r.intro.intro.proof

def derive : Tree (imp Reduction.data (imp Reduction.positive cover)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have a : Seq Γ Reduction.positive := Seq.top
  have l := (Seq.mp.liftTree LeftGraph.derive).mp h
  have p := h.second.second.second.first
  have c := h.second.first
  have u : Seq Γ (imp (Stage.elt g) (conj (mul I g g) (mul g I I))) :=
    c.second.second.first.inst g (by decide)
  have b : Seq Γ (imp (inductiveAtZero.change 0 1) (interval 1)) :=
    (Seq.mp.liftTree bounds).inst 1 (by decide)
  have r := b.mp a.first
  have f := ((Seq.mp.liftTree shorten).mp l.second.second.first).mp a.second.first
  have t := (Seq.mp.liftTree move).mp
    (Seq.pair p.second.first (Seq.pair l.second.second.second (Seq.pair r.second f)))
  have z := ((Seq.mp.liftTree base).mp r.first).mp f
  have g0 := ((Seq.mp.liftTree reset).mp p.first.second.second).mp z
  have s := (Seq.mp.liftTree successor).mp
    (Seq.pair l (Seq.pair (u.mp c.first.second).first (Seq.pair g0 t)))
  have i := Induction.guardedProof (test 0) ⟨by decide,by decide,by decide,by decide⟩
  have w := ((Seq.mp.liftTree i).mp z).mp s
  exact (((Seq.mp.liftTree finish).mp p.second.first).mp w).intro.intro.proof

end LTF.C.Hilbert.Readout.OrbitCover
