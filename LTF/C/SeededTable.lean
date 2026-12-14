import LTF.C.PoolSeeds

/-! Assemble a single separated pool, carrier, multiplication table and
height graph. No qualification for elementary transfer is imposed in
the plain instance. The last implication is deliberately retained. -/
namespace LTF.C.Hilbert.SeededTable
open Formula
open OpenB (context universal)
open Stage (carrier table g)
open Descent (I A R edge)
open Height (D gamma pool segments T)
open PoolHeights (plain)
open PoolSeeds (named)
open TraceNonunit (answer nonunit)
open RankRule (H)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def active := conj RankTable.genFacts (conj IntrinsicProduct.output
  (conj LeftUnit.firstRow (conj RankTable.rightUnit RankTable.measured)))
def realized := ex I (ex g (ex Descent.H active))
def structureOn := ex carrier (conj TraceCarrier.law (ex table
  (conj RowEquation.result realized)))
def seed := conj RankTable.admissible (all I (imp TraceUnit.identity HeightGraph.poolFacts))
def input := conj RankTable.built seed

/- The conditional totality in ColumnFamily.valid mentions the old height
graph. Keep only the facts independent of it, then prove totality again
from the nonunit calculation for the graph chosen by RankTable.measured. -/
private def column := conj ColumnFamily.details (IntrinsicProduct.graph R)
private def kept := conj (SegmentGraph.law segments) (conj TraceNonunit.fields
  (conj Height.recognize (conj (imp ColumnFamily.rows TraceUnit.firstRow)
    (IntrinsicProduct.graph R))))
private def family := all 49 (ex segments (ex R kept))

private def retain : Tree (imp TraceCarrier.law (imp IntrinsicProduct.output family)) := by
  let Γ := [IntrinsicProduct.output,TraceCarrier.law]
  have a : Seq Γ IntrinsicProduct.output := Seq.top
  have d : Seq Γ family := by
    apply Seq.gen 49 _ (fr (by decide +kernel))
    apply Seq.obtainEx a.spec _ (fr (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := column::ex R column::Γ
    have h : Seq Δ column := Seq.top
    have c : Seq Δ TraceCarrier.law := Seq.top.weak.weak.weak
    have f : Seq Δ TraceNonunit.fields := Seq.pair h.first.second.first
      (Seq.pair c h.first.second.second.first)
    have r := h.first.second.second.second
    have u : Seq Δ (imp ColumnFamily.rows TraceUnit.firstRow) :=
      Seq.intro (r.second.weak.mp Seq.top).first
    exact Seq.witness segments (Seq.witness R (Seq.pair h.first.first
      (Seq.pair f (Seq.pair r.first (Seq.pair u h.second)))))
  exact d.intro.intro.proof

private def totality : Tree (imp (Stage.elt 49) (imp TraceUnit.firstRow
    (imp nonunit TraceUnit.total))) := by
  let Γ := [nonunit,TraceUnit.firstRow,Stage.elt 49]
  have u : Seq Γ (conj (Stage.elt 49) TraceUnit.firstRow) :=
    Seq.pair Seq.top.weak.weak Seq.top.weak
  let n := all T (neg (conj (Stage.elt T) (conj (edge R I T)
    (all 48 (imp (edge R I 48) (eq T 48))))))
  have h : Seq (n::Γ) n := Seq.top
  have w : Seq Γ (answer.change 3 I) := Seq.deny u.weak (h.inst 49 (by decide))
  have d : Seq Γ TraceUnit.total := by
    apply Seq.gen 3 _ (fr (by decide))
    apply Seq.intro
    have a : Seq (neg answer::Stage.elt 3::Γ) nonunit := Seq.top.weak.weak
    have v : Seq (neg answer::Stage.elt 3::Γ) (neg (eq 3 I)) :=
      Seq.deny w.weak.weak.weak (((Seq.ax (.eqChange 3 I (neg answer)
        (by decide))).mp Seq.top).mp Seq.top.weak)
    exact Seq.raa ((a.spec.mp Seq.top.weak).mp v) Seq.top
  exact d.intro.intro.intro.proof

private def rebuild : Tree (imp kept column) := by
  have h : Seq [kept] kept := Seq.top
  have f := h.second.first
  have r := h.second.second
  have v : Seq [kept] ColumnFamily.valid := by
    apply Seq.intro
    have a : Seq [ColumnFamily.rows,kept] ColumnFamily.rows := Seq.top
    have u := r.second.first.weak.mp a
    have t := ((Seq.mp.liftTree totality).mp a.first.second).mp u
    have p := (Seq.mp.liftTree TraceNonunit.pointwise).mp f
    exact Seq.pair u (Seq.intro (Seq.intro
      (t.weak.weak.mp ((p.weak.weak.weak.mp Seq.top.weak).mp Seq.top))))
  exact (Seq.pair (Seq.pair h.first (Seq.pair f.first
    (Seq.pair f.second.second (Seq.pair r.first v)))) r.second.second).intro.proof

private def restore : Tree (imp family IntrinsicProduct.output) := by
  have a : Seq [family] family := Seq.top
  have v := (Seq.mp.liftTree (Stage.liftEx segments (Stage.liftEx R rebuild))).mp a.spec
  exact (Seq.gen 49 v (fr (by decide +kernel))).intro.proof

private def beforeHeight := conj RankTable.genFacts
  (conj family (conj LeftUnit.firstRow RankTable.rightUnit))

private def measure : Tree (imp beforeHeight (imp (ex Descent.H RankTable.measured)
    realized)) := by
  let Γ := [ex Descent.H RankTable.measured,beforeHeight]
  have h : Seq Γ beforeHeight := Seq.top.weak
  have d : Seq Γ realized := by
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    have c : Seq (RankTable.measured::Γ) IntrinsicProduct.output :=
      (Seq.mp.liftTree restore).mp h.second.first.weak
    have t : Seq (RankTable.measured::Γ) active := Seq.pair h.first.weak
      (Seq.pair c (Seq.pair h.second.second.first.weak
        (Seq.pair h.second.second.second.weak Seq.top)))
    exact Seq.witness I (Seq.witness g (Seq.witness Descent.H t))
  exact d.intro.intro.proof

private def atGenerators : Tree (imp TraceCarrier.law (imp seed
    (imp RankTable.generators realized))) := by
  let Γ := [RankTable.generators,seed,TraceCarrier.law]
  have a : Seq Γ seed := Seq.top.weak
  have u : Seq Γ RankTable.generators := Seq.top
  have c : Seq Γ TraceCarrier.law := Seq.top.weak.weak
  have d : Seq Γ realized := by
    apply Seq.obtainEx (u.mp a.first) _ (fr (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := RankTable.live::ex g RankTable.live::Γ
    have h : Seq Δ RankTable.live := Seq.top
    have p := a.second.spec.weak.weak.mp h.first.second.first
    have s := h.second.second.second.second.mp p
    have r := ((Seq.mp.liftTree retain).mp c.weak.weak).mp h.second.first
    have t : Seq Δ beforeHeight := Seq.pair h.first (Seq.pair r
      (Seq.pair h.second.second.first h.second.second.second.first))
    exact ((Seq.mp.liftTree measure).mp t).mp s
  exact d.intro.intro.intro.proof

def realize : Tree (imp input structureOn) := by
  have h : Seq [input] input := Seq.top
  have d : Seq [input] structureOn := by
    apply Seq.obtainEx h.first _ (fr (by decide +kernel)) (by decide +kernel)
    let w := conj TraceCarrier.law (ex table RankTable.implementation)
    have a : Seq [w,input] w := Seq.top
    apply Seq.obtainEx a.second _ (fr (by decide +kernel)) (by decide +kernel)
    have t : Seq [RankTable.implementation,w,input] RankTable.implementation := Seq.top
    have v := (((Seq.mp.liftTree atGenerators).mp a.first.weak).mp h.second.weak.weak).mp t.second
    exact Seq.witness carrier (Seq.pair a.first.weak
      (Seq.witness table (Seq.pair t.first v)))
  exact d.intro.proof

def tableFor (p : Formula) := ex 63 (ex pool
  (conj PoolSeparation.bounds (conj (PoolHeights.law p) structureOn)))
def fixed (p : Formula) := conj (conj PoolSeeds.initial named) (PoolHeights.admission p)
def result := ex A (conj named (tableFor plain))

private def quantified : Tree (imp PoolHeights.qualified (imp (mem gamma A)
    (all I (imp TraceUnit.identity HeightGraph.poolFacts)))) := by
  let Γ := [mem gamma A,PoolHeights.qualified]
  have h : Seq Γ (imp TraceUnit.identity HeightGraph.poolFacts) :=
    ((Seq.mp.liftTree PoolHeights.fromQualified).mp Seq.top.weak).mp Seq.top
  exact (Seq.gen I h (fr (by decide +kernel))).intro.intro.proof

/-- A more restrictive formula can be used without changing any of
the constructions following selection. -/
def filtered (p : Formula) (n : PoolSeparation.Names (PoolHeights.policy p))
    (freshPool : (fixed p).occurs pool = false)
    (freshBound : (fixed p).occurs 63 = false) :
    Tree (imp (fixed p) (tableFor p)) := by
  have a : Seq [fixed p] (fixed p) := Seq.top
  have t := (Seq.mp.liftTree PoolSeeds.total).mp a.first.first
  have r := (Seq.mp.liftTree (PoolHeights.selectWith p n)).mp t
  let w := conj (PoolSeparation.output (PoolHeights.policy p)) PoolHeights.goal
  have d : Seq [fixed p] (tableFor p) := by
    apply Seq.obtainEx r _ (fr (by simp [freshBound])) (by simp [tableFor,ex,occurs])
    apply Seq.obtainEx Seq.top _ (fr (by simp [ex,occurs,freshPool])) (by simp [tableFor,ex,occurs])
    let Δ := [w,ex pool w,fixed p]
    have q : Seq Δ w := Seq.top
    have f := a.first.first.second.second.second.second.second
    have qh := (Seq.mp.liftTree (PoolHeights.project p)).mp q.first.second.first
    have s : Seq Δ seed := Seq.pair (q.first.second.second.mp a.second.weak.weak)
      (((Seq.mp.liftTree quantified).mp qh).mp a.first.second.second.first.weak.weak)
    have m := (Seq.mp.liftTree realize).mp (Seq.pair f.spec.spec.weak.weak s)
    exact Seq.witness 63 (Seq.witness pool
      (Seq.pair q.first.first (Seq.pair q.first.second.first m)))
  exact d.intro.proof

def derive : Tree (imp PoolSeeds.initial result) := by
  have h : Seq [PoolSeeds.initial] PoolSeeds.initial := Seq.top
  have a := (Seq.mp.liftTree PoolSeeds.name).mp h.second.first
  have d : Seq [PoolSeeds.initial] result := by
    apply Seq.obtainEx a _ (fr (by decide +kernel)) (by decide +kernel)
    have u : Seq [named,PoolSeeds.initial] named := Seq.top
    have s := (((Seq.mp.liftTree PoolSeeds.admitSeeds).mp h.first.weak).mp
      h.second.first.weak).mp u.second
    have c : Seq [named,PoolSeeds.initial] (fixed plain) := Seq.pair (Seq.pair h.weak u) s
    have v := (Seq.mp.liftTree (filtered plain PoolHeights.names
      (by decide +kernel) (by decide +kernel))).mp c
    exact Seq.witness A (Seq.pair u v)
  exact d.intro.proof

def atGamma := ex H (conj ProductAmbient.hierarchy
  (ex D (conj (EntryCanon.query H gamma D) result)))

def specialize : Tree (imp PoolSeeds.source (imp C2.matrix
    (imp CriticalColumns.result atGamma))) := by
  let Γ := [CriticalColumns.result,C2.matrix,PoolSeeds.source]
  have h : Seq Γ (conj PoolSeeds.source C2.matrix) :=
    Seq.pair Seq.top.weak.weak Seq.top.weak
  have d : Seq Γ atGamma := by
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    let w := conj ProductAmbient.hierarchy (ex D RankColumns.selected)
    have z : Seq (w::Γ) w := Seq.top
    apply Seq.obtainEx z.second _ (fr (by decide +kernel)) (by decide +kernel)
    have v : Seq (RankColumns.selected::w::Γ) RankColumns.selected := Seq.top
    have t := (Seq.mp.liftTree derive).mp
      (Seq.pair h.first.weak.weak (Seq.pair h.second.weak.weak v))
    exact Seq.witness H (Seq.pair z.first.weak (Seq.witness D (Seq.pair v.first t)))
  exact d.intro.intro.intro.proof

def clause := imp C2.matrix (imp CriticalColumns.unbounded atGamma)
def collect : Seq context clause := by
  let Γ := CriticalColumns.unbounded::C2.matrix::context
  have a : Seq Γ C2.matrix := Seq.top.weak
  have r := (CriticalColumns.collect.weak.weak.mp a).mp Seq.top
  exact ((((Seq.mp.liftTree specialize).mp PoolSeeds.collect.weak.weak).mp a).mp r).intro.intro

def tape : Checked (universal clause) := compile (PointSequence.universalize collect.proof 10)

#check tape
#print axioms tape
#check filtered
#print axioms filtered
end LTF.C.Hilbert.SeededTable
