import LTF.C.GeometryColumns

/-! Read the row, ordinal bound and endpoint entries on the actual
left and right graphs of the geometry interface. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (edge H R A X)
open Stage (g elt mul)
open CommonRank (pieceAt)
open Height (D segments)

set_option maxRecDepth 8192

def fullRow := all 110 (all 111 (iff (edge Right.L 110 111)
  (conj (elt 110) (mul g 110 111))))
def initialQ := all 4 (imp (vacuous 4) (conj (edge Orbit.Q 4 g)
  (all 15 (imp (edge Orbit.Q 4 15) (eq 15 g)))))
def leftGraphs := conj selected (conj fullRow (conj initialQ
  (conj Orbit.indices (conj Orbit.values Orbit.recurrence))))
def prefixU := all 110 (all 111 (iff (edge Right.U 110 111)
  (conj (mem 110 80) (edge 87 110 111))))
def prefixP := conj (all 4 (imp (vacuous 4)
  (conj (edge Right.P 4 g) (all 15 (imp (edge Right.P 4 15) (eq 15 g))))))
  (conj Right.powers (ex 15 (edge Right.P 0 15)))
def powers := conj leftGraphs (conj prefixU prefixP)
def rows := all 110 (imp (elt 110) (ex 111 (conj (edge Diagonal.cuts 110 111)
  (all 112 (imp (edge Diagonal.cuts 110 112) (eq 111 112))))))
def cutsLaw := all 110 (all 111 (imp (edge Diagonal.cuts 110 111)
  (conj (elt 110) (all 112 (all 113 (iff (edge 111 112 113) (pieceAt 110 112 113)))))))
def system := conj powers (conj rows cutsLaw)


def carrierLeft : Rule leftGraphs carrierData := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  exact h.first.first.first.first.first.intro.proof

def row : Rule leftGraphs Stage.row := by
  have h : Seq [leftGraphs] leftGraphs := Seq.top
  have t : Seq [leftGraphs] (iff (edge Right.L 42 43)
      (conj (elt 42) (mul g 42 43))) :=
    (h.second.first.inst 42 (by decide)).inst 43 (by decide)
  have z := Seq.gen 43 t.first (by intro q hq; obtain rfl := List.mem_singleton.mp hq; decide +kernel)
  exact (Seq.gen 42 z (by intro q hq; obtain rfl := List.mem_singleton.mp hq; decide +kernel)).intro.proof

private def trans : Rule carrierData (transitive A) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have l : Seq [carrierData] limits := h.first.first.first.first.second.first
  have t : Seq [carrierData] (transitive 90) :=
    Alpha.convert l.second.second.first.first (by decide +kernel)
  let a := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have m : Seq [carrierData] (imp (transitive 90) (imp (succAt 90 A)
      (conj (transitive A) (mem 90 A)))) :=
    ((Seq.mp.liftTree a).inst 90 (by decide)).inst A (by decide)
  exact ((m.mp t).mp h.second.second.second.first).first.intro.proof

def boundTrans : Rule leftGraphs (transitive A) := by
  have h : Seq [leftGraphs] carrierData := ⟨carrierLeft⟩
  exact ((Seq.mp.liftTree trans).mp h).intro.proof

private def omegaSet := conj (mem 60 27) (all 0 (iff (mem 0 60) Statement.inductiveAtZero))
private def indexBound := conj (transitive A)
  (conj (mem 90 A) (conj (mem 27 90) (ex 60 omegaSet)))

private theorem freshIndex {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def smallIndices : Rule indexBound Orbit.bounded := by
  let Γ := [Statement.inductiveAtZero,indexBound]
  have h : Seq Γ indexBound := Seq.top.weak
  have a : Seq Γ (imp (mem 90 A) (all 2 (imp (mem 2 90) (mem 2 A)))) :=
    h.first.inst 90 (by decide)
  have t : Seq Γ (imp (mem 27 90) (mem 27 A)) := (a.mp h.second.first).inst 27 (by decide)
  have b : Seq Γ (imp (mem 27 A) (all 2 (imp (mem 2 27) (mem 2 A)))) :=
    h.first.inst 27 (by decide)
  have u : Seq Γ (imp (mem 60 27) (mem 60 A)) :=
    (b.mp (t.mp h.second.second.first)).inst 60 (by decide)
  have c : Seq Γ (imp (mem 60 A) (all 2 (imp (mem 2 60) (mem 2 A)))) :=
    h.first.inst 60 (by decide)
  have w : Seq Γ (mem 0 A) := by
    apply Seq.obtainEx h.second.second.second _ (freshIndex (by decide)) (by decide)
    have z : Seq (omegaSet::Γ) omegaSet := Seq.top
    have v : Seq (omegaSet::Γ) (imp (mem 0 60) (mem 0 A)) :=
      (c.weak.mp (u.weak.mp z.first)).inst 0 (by decide)
    exact v.mp (z.second.spec.second.mp Seq.top.weak)
  exact (Seq.gen 0 w.intro (freshIndex (by decide))).intro.proof

def bounded : Rule leftGraphs Orbit.bounded := by
  have h : Seq [leftGraphs] carrierData := ⟨carrierLeft⟩
  have l : Seq [leftGraphs] layered := h.first.first.first.first
  have w : Seq [leftGraphs] (ex 60 omegaSet) :=
    Alpha.convert l.second.first.second.first (by decide +kernel)
  have s := h.second.second.second.first
  have m : Seq [leftGraphs] (iff (mem 90 A) (imp (neg (mem 90 90)) (eq 90 90))) :=
    s.inst 90 (by decide)
  have k := m.second.mp (Seq.intro (Seq.ax (.refl 90)))
  have x : Seq [leftGraphs] last := l.first.second.second.second.second
  have r := (Seq.mp.liftTree trans).mp h
  have f : Seq [leftGraphs] indexBound :=
    Seq.pair r (Seq.pair k (Seq.pair x.second.second.second.second.first w))
  exact ((Seq.mp.liftTree smallIndices).mp f).intro.proof

#print axioms bounded

private def uAtZero : Rule (conj prefixU (conj (succAt 0 80) (edge 87 0 95))) (edge Right.U 0 95) := by
  let p := conj prefixU (conj (succAt 0 80) (edge 87 0 95))
  have h : Seq [p] p := Seq.top
  have v : Seq [p] (iff (mem 0 80) (imp (neg (mem 0 0)) (eq 0 0))) :=
    h.second.first.inst 0 (by decide)
  have a := v.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have w : Seq [p] (iff (edge Right.U 0 95) (conj (mem 0 80) (edge 87 0 95))) :=
    (h.first.inst 0 (by decide)).inst 95 (by decide)
  exact (w.second.mp (Seq.pair a h.second.second)).intro.proof

private def bothAtZero : Rule (conj (edge Right.U 0 95) (ex 15 (edge Right.P 0 15))) Stage.endpoints := by
  let p := conj (edge Right.U 0 95) (ex 15 (edge Right.P 0 15))
  have h : Seq [p] p := Seq.top
  have d : Seq [p] Stage.endpoints := by
    apply Seq.obtainEx h.second _ (by intro q hq; obtain rfl := List.mem_singleton.mp hq; decide) (by decide)
    apply Seq.witness 15
    let n := all 16 (neg (Right.entries 0 15 16))
    have a : Seq [n,edge Right.P 0 15,p] n := Seq.top
    have x : Seq [edge Right.P 0 15,p] (edge Right.P 0 15) := Seq.top
    exact Seq.deny (Seq.pair x h.first.weak).weak (a.inst 95 (by decide))
  exact d.intro.proof

def endpoints : Rule powers Stage.endpoints := by
  have h : Seq [powers] powers := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first
  have s : Seq [powers] seed := c.first.first.first.first.first
  have u := (Seq.mp.liftTree uAtZero).mp (Seq.pair h.second.first
    (Seq.pair s.first.second.first s.second.second.second.second.first))
  exact ((Seq.mp.liftTree bothAtZero).mp (Seq.pair u h.second.second.second.second)).intro.proof

#check endpoints
#print axioms endpoints
#print axioms row
#print axioms boundTrans
end LTF.C.Hilbert.C2.Geometry
