import LTF.C.RankColumns

/-! The column theorem at the actual predecessor of the last point.
Only the unboundedness clause of the limit test remains here. -/
namespace LTF.C.Hilbert.CriticalColumns
open Formula OpenB
open RankRule (H)
open Height (gamma D)
open ProductAmbient (ord hierarchy)
open RankColumns (limit selected atLimits)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def unbounded := LimitPair.step.change 30 gamma
def down := LimitPair.down.change 30 gamma
def linear := LimitPair.linear.change 30 gamma
def result := ex H (conj hierarchy (ex D selected))

private def smaller := [mem gamma 1,ord]
private def includePoint : Seq smaller
    (all 41 (imp (mem 41 gamma) (mem 41 1))) := by
  have h : Seq smaller ord := Seq.top.weak
  exact (h.first.inst gamma (by decide)).mp Seq.top

private def downward : Seq smaller down := by
  have h : Seq smaller ord := Seq.top.weak
  have a : Seq smaller (imp (mem 36 gamma) (mem 36 1)) :=
    includePoint.inst 36 (by decide)
  exact Seq.gen 36 (Seq.intro (h.second.first.spec.weak.mp (a.weak.mp Seq.top)))
    (fr (by decide))

private def linearity : Seq smaller linear := by
  have h : Seq smaller ord := Seq.top.weak
  have a : Seq smaller (imp (mem 34 gamma) (mem 34 1)) :=
    includePoint.inst 34 (by decide)
  have b : Seq smaller (imp (mem 35 gamma) (mem 35 1)) :=
    includePoint.inst 35 (by decide)
  let p := conj (mem 34 gamma) (mem 35 gamma)
  have s : Seq (p::smaller) p := Seq.top
  have t := h.second.second.first.spec.spec.weak.mp
    (Seq.pair (a.weak.mp s.first) (b.weak.mp s.second))
  exact Seq.gen 34 (Seq.gen 35 t.intro (fr (by decide))) (fr (by decide))

def inSource : Tree (imp C2.matrix (mem gamma 1)) := by
  have m : Seq [C2.matrix] C2.matrix := Seq.top
  have e : Seq [C2.matrix] (eq 34 gamma) := m.second.first.second
  have h : Seq [C2.matrix] (mem 34 1) := m.first.first.second.first.second
  have r : Seq [C2.matrix] (mem gamma 1) := eqMove e h rfl
  exact r.intro.proof

def test : Tree (imp low (imp C2.matrix (imp unbounded limit))) := by
  let Γ := [unbounded,C2.matrix,low]
  have a : Seq Γ C2.matrix := Seq.top.weak
  have b : Seq Γ low := Seq.top.weak.weak
  have m := (Seq.mp.liftTree inSource).mp a
  have h := (Seq.mp.liftTree ProductAmbient.ordOfLow).mp b
  have d := ((Seq.mp.liftTree downward.intro.intro.proof).mp h).mp m
  have l := ((Seq.mp.liftTree linearity.intro.intro.proof).mp h).mp m
  have z : Seq Γ limit := Seq.pair d (Seq.pair l Seq.top)
  exact z.intro.intro.intro.proof

def specialize : Tree (imp RankColumns.result (imp low
    (imp C2.matrix (imp unbounded result)))) := by
  let Γ := [unbounded,C2.matrix,low,RankColumns.result]
  have a : Seq Γ C2.matrix := Seq.top.weak
  have h : Seq Γ low := Seq.top.weak.weak
  have r : Seq Γ RankColumns.result := Seq.top.weak.weak.weak
  have t := (((Seq.mp.liftTree test).mp h).mp a).mp Seq.top
  have x := (Seq.mp.liftTree inSource).mp a
  have b : Seq Γ result := by
    apply Seq.obtainEx r _ (fr (by decide +kernel)) (by decide +kernel)
    have w : Seq (conj hierarchy atLimits::Γ) (conj hierarchy atLimits) := Seq.top
    exact Seq.witness H (Seq.pair w.first ((w.second.spec.mp x.weak).mp t.weak))
  exact b.intro.intro.intro.intro.proof

def clause := imp C2.matrix (imp unbounded result)
def collect : Seq context clause := by
  have h : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  exact ((Seq.mp.liftTree specialize).mp RankColumns.collect).mp h

def tape : Checked (universal clause) :=
  compile (PointSequence.universalize collect.proof 10)

#check tape
#print axioms tape
end LTF.C.Hilbert.CriticalColumns
