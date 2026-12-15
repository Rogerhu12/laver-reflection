import LTF.C.BeforeClosure
import LTF.U1.Geometry
import LTF.C.Readout.Orbit
import LTF.C.SuccTrans

/-! Projections and index bounds for the third geometry package. All
    implications here produce trees for the pure membership calculus. -/
namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge H A R)
open Height (T K D F pool describes clean)
open Stage (elt g mul)
open Orbit (Q)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- The right factor is fixed before closure, without a product graph. -/
abbrev beforeTicket := C2.Geometry.Before.input

def ticketCarrier : Rule beforeTicket carrierData := by
  have h : Seq [beforeTicket] beforeTicket := Seq.top
  exact h.first.intro.proof

def lateCarrier : Rule ticket carrierData := by
  have h : Seq [ticket] ticket := Seq.top
  exact h.first.first.first.intro.proof

def graphCarrier : Rule leftGraphs carrierData := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  exact h.first.first.first.first.first.intro.proof

private def readHeight : Rule fibres Height.record := by
  let rhs := fun f => conj (mem f pool) (conj (describes D T f) (edge f 27 2))
  let a := conj (mem K pool) (edge K 27 2)
  let b := conj (clean T) (describes D T K)
  let Γ := [b,a,fibres]
  have h : Seq Γ fibres := Seq.top.weak.weak
  have k : Seq Γ a := Seq.top.weak
  have t : Seq Γ b := Seq.top
  have e : Seq Γ (iff (edge H T 2) (conj (clean T) (ex 111 (rhs 111)))) :=
    (h.inst T (by decide)).inst 2 (by decide)
  have r : Seq Γ (rhs K) := Seq.pair k.first (Seq.pair t.second k.second)
  have w : Seq Γ (ex 111 (rhs 111)) := by
    apply Seq.deny r.weak
    have n : Seq (all 111 (neg (rhs 111))::Γ) (all 111 (neg (rhs 111))) := Seq.top
    exact n.inst K (by decide)
  have u := Seq.gen T (e.second.mp (Seq.pair t.first w)).intro.intro (fresh (by decide))
  have v := Seq.gen 2 u (fresh (by decide))
  exact (Seq.gen K v (fresh (by decide))).intro.proof

def carrierFibres : Rule carrierData fibres := by
  have h : Seq [carrierData] carrierData := Seq.top
  exact h.second.second.first.intro.proof

/-- G21. Record precisely the height of K, with no choice of a section of H. -/
def record : Rule ticket Height.record :=
  cut lateCarrier (cut carrierFibres readHeight)

/-- The converse direction returns the guard needed by the corrected G23.
    Keep the edge to the original height inside the same existential. -/
def sourceFacts := all 1 (all 3 (imp Height.source
  (conj (clean 3) (ex F (conj representative (edge F 27 1))))))

private def invertHeight : Rule fibres sourceFacts := by
  let rhs := fun f => conj (mem f pool) (conj (describes D 3 f) (edge f 27 1))
  let Γ := [Height.source,fibres]
  have h : Seq Γ fibres := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top
  have e : Seq Γ (iff (edge H 3 1) (conj (clean 3) (ex 111 (rhs 111)))) :=
    (h.inst 3 (by decide)).inst 1 (by decide)
  have a := e.first.mp s.second.second
  let body := fun f => conj (conj (mem f pool) (describes D 3 f)) (edge f 27 1)
  have w : Seq Γ (ex F (body F)) := by
    apply Seq.obtainEx a.second _ (fresh (by decide)) (by decide)
    let Δ := rhs 111 :: Γ
    have d : Seq Δ (rhs 111) := Seq.top
    have v : Seq Δ (body 111) := Seq.pair (Seq.pair d.first d.second.first) d.second.second
    apply Seq.deny v.weak
    have n : Seq (all F (neg (body F))::Δ) (all F (neg (body F))) := Seq.top
    exact n.inst 111 (by decide)
  have t := Seq.gen 3 (Seq.pair a.first w).intro (fresh (by decide))
  exact (Seq.gen 1 t (fresh (by decide))).intro.proof

def beforeGuard : Rule beforeTicket sourceFacts :=
  cut ticketCarrier (cut carrierFibres invertHeight)

def sourceGuard : Rule ticket sourceFacts :=
  cut lateCarrier (cut carrierFibres invertHeight)

private def forward : Rule fullRow Stage.row := by
  have h : Seq [fullRow] fullRow := Seq.top
  have e : Seq [fullRow] (iff (edge Right.L 42 43) (conj (elt 42) (mul g 42 43))) :=
    (h.inst 42 (by decide)).inst 43 (by decide)
  have v := Seq.gen 43 e.first (fresh (by decide))
  exact (Seq.gen 42 v (fresh (by decide))).intro.proof

/-- G28. The forward row is read from the very same curried table. -/
def row : Rule leftGraphs Stage.row := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  exact ((Seq.mp.liftTree forward).mp h.second.first).intro.proof

private def axes := conj (transitive 27) (conj (transitive 90)
  (conj (mem 27 90) (succAt 90 A)))
private def omegaAt := conj (mem 100 27)
  (all 0 (iff (mem 0 100) Statement.inductiveAtZero))

private def levelsOf : Rule carrierData (conj axes (ex 100 omegaAt)) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have l : Seq [carrierData] layered := h.first.first.first.first
  have k := l.second.first
  have a : Seq [carrierData] (transitive 27) := Alpha.convert k.first.first.first (by decide)
  have b : Seq [carrierData] (transitive 90) := Alpha.convert k.second.second.first.first (by decide)
  have t : Seq [carrierData] (mem 27 90) := l.first.second.second.second.second.second.second.second.second.first
  have w : Seq [carrierData] (ex 100 omegaAt) := Alpha.convert k.second.first (by decide +kernel)
  have z : Seq [carrierData] axes := Seq.pair a (Seq.pair b (Seq.pair t h.second.second.second.first))
  exact (Seq.pair z w).intro.proof

private def successor : Rule axes (conj (transitive A) (mem 90 A)) := by
  have h : Seq [axes] axes := Seq.top
  have u := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have r : Seq [axes] (imp (transitive 90) (imp (succAt 90 A)
      (conj (transitive A) (mem 90 A)))) :=
    ((Seq.mp.liftTree u).inst 90 (by decide)).inst A (by decide)
  exact ((r.mp h.second.first).mp h.second.second.second).intro.proof

private def bound : Rule (conj axes (ex 100 omegaAt)) Orbit.bounded := by
  let p := conj axes (ex 100 omegaAt)
  have h : Seq [p] p := Seq.top
  have r := (Seq.mp.liftTree successor).mp h.first
  have inside : Seq [p] Orbit.bounded := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [Statement.inductiveAtZero,omegaAt,p]
    have w : Seq Γ omegaAt := Seq.top.weak
    have m := w.second.spec.second.mp (Seq.top : Seq Γ Statement.inductiveAtZero)
    have a : Seq Γ (imp (mem 100 27) (all 2 (imp (mem 2 100) (mem 2 27)))) :=
      h.first.first.weak.weak.inst 100 (by decide)
    have b : Seq Γ (imp (mem 27 90) (all 2 (imp (mem 2 27) (mem 2 90)))) :=
      h.first.second.first.weak.weak.inst 27 (by decide)
    have c : Seq Γ (imp (mem 90 A) (all 2 (imp (mem 2 90) (mem 2 A)))) :=
      r.first.weak.weak.inst 90 (by decide)
    have i : Seq Γ (imp (mem 0 100) (mem 0 27)) := (a.mp w.first).inst 0 (by decide)
    have j : Seq Γ (imp (mem 0 27) (mem 0 90)) :=
      (b.mp h.first.second.second.first.weak.weak).inst 0 (by decide)
    have k : Seq Γ (imp (mem 0 90) (mem 0 A)) := (c.mp r.second.weak.weak).inst 0 (by decide)
    exact k.mp (j.mp (i.mp m))
  exact inside.intro.proof

/-- The bound is available before constructing Q. In particular slot zero
    of the seed does not become the universally quantified orbit index. -/
def boundedAt : Rule carrierData Orbit.bounded := cut levelsOf bound

/-- G29. -/
def bounded : Rule leftGraphs Orbit.bounded := cut graphCarrier boundedAt

/-- G31. -/
def boundTrans : Rule leftGraphs (transitive A) :=
  cut graphCarrier (cut levelsOf (cut project (cut successor project)))

end LTF.UG3
