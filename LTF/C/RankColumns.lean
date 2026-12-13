import LTF.C.RankTable
import LTF.C.SourcePower
import LTF.C.C2

/-! The actual source hierarchy supplies a common carrier at each
limit index below the source. The carrier binder surrounds all the
columns, which can have distinct segment relations. -/
namespace LTF.C.Hilbert.RankColumns
open Formula OpenB LTF
open RankRule (H)
open Height (D gamma)
open ProductAmbient (ord hierarchy atPoint)
open EntryCanon (query)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def limit := LimitPair.limit.change 30 gamma
def tables := all Height.pool (all Descent.A RankTable.built)
def selected := conj (query H gamma D)
  (conj (mem D 3) (conj (LevelQuery.cells D) tables))
def atLimits := all gamma (imp (mem gamma 1) (imp limit (ex D selected)))
def result := ex H (conj hierarchy atLimits)

private def inputs := [atPoint,limit,mem gamma 1,hierarchy,ord]

private def fromPoint : Seq inputs selected := by
  have v : Seq inputs atPoint := Seq.top
  have p : Seq inputs (mem gamma 1) := Seq.top.weak.weak
  have g : Seq inputs hierarchy := Seq.top.weak.weak.weak
  have o : Seq inputs ord := Seq.top.weak.weak.weak.weak
  have t : Seq inputs (Endpoint.trans gamma) :=
    (o.second.first.inst gamma (by decide)).mp p
  have z : Seq inputs (imp (mem gamma 1)
      (all 41 (imp (mem 41 gamma) (mem 41 1)))) :=
    o.first.inst gamma (by decide)
  have w : Seq inputs (imp (mem 36 gamma) (mem 36 1)) :=
    (z.mp p).inst 36 (by decide)
  have u : Seq inputs (all 36 (imp (mem 36 gamma) (ex 37 (query H 36 37)))) :=
    Seq.gen 36 (Seq.intro
      (g.first.first.second.second.spec.weak.mp (w.weak.mp Seq.top)))
      (fr (by decide +kernel))
  have i : Seq inputs SegmentWindow.input :=
    Seq.pair (Seq.pair g.first.first.first
      (Seq.pair v.first (Seq.pair u Seq.top.weak))) t
  have a : Seq inputs (conj (mem D 3) tables) := by
    apply Seq.obtainEx v.second.first _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := conj (eq 41 3) TraceProduct.ambient :: inputs
    have h : Seq Δ (conj (eq 41 3) TraceProduct.ambient) := Seq.top
    have pow := (((Seq.mp.liftTree SourcePower.derive).mp o.weak).mp g.weak).mp h.first
    have geo : Seq Δ ColumnFamily.geometric := Seq.pair i.weak h.second
    have y := (Seq.mp.liftTree RankTable.derive).mp (Seq.pair geo pow)
    have r := Seq.gen Descent.A y (fr (by decide +kernel))
    have m : Seq Δ (mem D 3) := eqMove h.first h.second.second.first rfl
    exact Seq.pair m (Seq.gen Height.pool r (fr (by decide +kernel)))
  exact Seq.pair v.first (Seq.pair a.first
    (Seq.pair (v.second.second.mp Seq.top.weak) a.second))

private def atEveryLimit : Tree (imp ord (imp ProductAmbient.result result)) := by
  let Γ := [ProductAmbient.result,ord]
  have r : Seq Γ result := by
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    let w := conj hierarchy ProductAmbient.each
    have a : Seq (w::Γ) w := Seq.top
    have h : Seq (w::Γ) atLimits := by
      apply Seq.gen gamma _ (fr (by decide +kernel))
      apply Seq.intro
      apply Seq.intro
      let Δ := limit::mem gamma 1::w::Γ
      have s : Seq Δ (ex D atPoint) := a.second.weak.weak.spec.mp Seq.top.weak
      apply Seq.obtainEx s _ (fr (by decide +kernel)) (by decide +kernel)
      let d := fromPoint.intro.intro.intro.intro.intro.proof
      have o : Seq (atPoint::Δ) ord := Seq.top.weak.weak.weak.weak.weak
      have x := ((Seq.mp.liftTree d).mp o).mp a.first.weak.weak.weak
      exact Seq.witness D (((x.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top)
    exact Seq.witness H (Seq.pair a.first h)
  exact r.intro.intro.proof

def derive : Tree (imp (conj low domainStage) result) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have o := (Seq.mp.liftTree ProductAmbient.ordOfLow).mp h.first
  have s := (Seq.mp.liftTree ProductAmbient.derive).mp h
  exact (((Seq.mp.liftTree atEveryLimit).mp o).mp s).intro.proof

def collect : Seq context result := by
  have h : Seq context domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have l : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  exact (Seq.mp.liftTree derive).mp (Seq.pair l h)

def tape : Checked (universal result) := compile (PointSequence.universalize collect.proof 10)

def facts := conj C2.facts result
def remaining := universal (imp ChainTail.result (imp facts C2.needed))

def reduce : Tree (imp remaining C2.remaining) := by
  let Γ := ChainTail.result::context
  let p := imp facts C2.needed
  have d : Seq Γ (imp p (imp C2.facts C2.needed)) := by
    have r : Seq (C2.facts::p::Γ) result := collect.weak.weak.weak
    have f : Seq (C2.facts::p::Γ) p := Seq.top.weak
    exact (f.mp (Seq.pair Seq.top r)).intro.intro
  exact DirectRules.cut Γ 10 d

def finish (d : Checked remaining) : Checked Direct.segmentInput :=
  C2.finish (step (compile reduce) d)

#check tape
#print axioms tape
#check finish
#print axioms finish
end LTF.C.Hilbert.RankColumns
