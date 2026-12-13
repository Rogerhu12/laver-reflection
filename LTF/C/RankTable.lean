import LTF.C.ColumnFamily
import LTF.C.ProductAmbient
import LTF.C.MembershipImage
import LTF.C.HeightGraph
import LTF.C.TraceIdentity

/-! The row graph is separated in one ambient level. Its definition
is independent of the identity and of the two later height predicates. -/
namespace LTF.C.Hilbert.RankTable
open Formula OpenB
open Height (D segments gamma pool)
open Stage (elt table carrier g)
open Descent (I)
open RankRule (H)
open ProductAmbient (hierarchy ord atPoint)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def geometric := conj ColumnFamily.geometric RowBox.power
def genFacts := conj (conj (elt I) (elt g)) (conj TraceUnit.identity
  (conj (Height.clean g) (Height.describes D g 5)))
def height := conj Height.record (conj Stage.covered TableColumns.interpolate)
def assembled := conj TableColumns.output LeftUnit.columnAtGenerator
def measured := conj HeightGraph.output (imp TableColumns.interpolate assembled)
def available := imp HeightGraph.poolFacts (ex Descent.H measured)
def rightUnit := imp MembershipImage.valid Stage.units
def live := conj genFacts (conj IntrinsicProduct.output
  (conj LeftUnit.firstRow (conj rightUnit available)))
def admissible := conj TraceIdentity.admitsIdentity (mem 5 pool)
def generators := imp admissible (ex I (ex g live))
def implementation := conj RowEquation.result generators
def built := ex carrier (conj TraceCarrier.law (ex table implementation))

private def common := conj geometric (conj TraceCarrier.law RowEquation.result)

private def supply : Tree (imp TraceCarrier.law (imp (elt I)
    (imp (all Descent.H (imp height assembled)) available))) := by
  let Γ := [HeightGraph.poolFacts,all Descent.H (imp height assembled),elt I,TraceCarrier.law]
  have c : Seq Γ TraceCarrier.law := Seq.top.weak.weak.weak
  have u : Seq Γ (all Descent.H (imp height assembled)) := Seq.top.weak
  have w := (Seq.mp.liftTree HeightGraph.derive).mp (Seq.pair c (Seq.pair Seq.top.weak.weak Seq.top))
  have s : Seq Γ (ex Descent.H measured) := by
    apply Seq.obtainEx w _ (fr (by decide +kernel)) (by decide +kernel)
    have a : Seq (HeightGraph.output::Γ) HeightGraph.output := Seq.top
    have d : Seq (TableColumns.interpolate::HeightGraph.output::Γ) height :=
      Seq.pair a.second.first.weak (Seq.pair a.second.second.weak Seq.top)
    exact Seq.witness Descent.H (Seq.pair a (u.spec.weak.weak.mp d).intro)
  exact s.intro.intro.intro.intro.proof

private def forIdentity : Tree (imp common (imp genFacts live)) := by
  let Γ := [genFacts,common]
  have a : Seq Γ genFacts := Seq.top
  have h : Seq Γ common := Seq.top.weak
  have c := ((Seq.mp.liftTree ColumnFamily.realize).mp h.first.first).mp h.second.first
  have f := Seq.gen 49 c (fr (by decide +kernel))
  have v := (Seq.mp.liftTree IntrinsicProduct.derive).mp f
  have left := (Seq.mp.liftTree LeftUnit.derive).mp
    (Seq.pair h.second.second (Seq.pair v (Seq.pair a.first.first a.second.first)))
  have unitProof : Seq Γ rightUnit := by
    apply Seq.intro
    have v : Seq (MembershipImage.valid::Γ) MembershipImage.input :=
      Seq.pair h.first.first.first.weak (Seq.pair h.second.first.weak
        (Seq.pair h.second.second.weak (Seq.pair
          (Seq.pair a.first.first.weak a.second.first.weak) Seq.top)))
    exact ((Seq.mp.liftTree MembershipImage.units).mp left.weak).mp v
  have k : Seq Γ (imp height assembled) := by
    apply Seq.intro
    have t : Seq (height::Γ) TableColumns.hypotheses :=
      Seq.pair (Seq.pair a.first.first.weak a.second.first.weak) Seq.top
    have r := (Seq.mp.liftTree TableColumns.derive).mp
      (Seq.pair h.second.second.weak (Seq.pair v.weak t))
    exact Seq.pair r (((Seq.mp.liftTree LeftUnit.atGenerator).mp a.first.second.weak).mp r)
  have k0 := Seq.gen Descent.H k (fr (by decide +kernel))
  have r := (((Seq.mp.liftTree supply).mp h.second.first).mp a.first.first).mp k0
  exact (Seq.pair a (Seq.pair v (Seq.pair left (Seq.pair unitProof r)))).intro.intro.proof

private def cells : Tree (imp ColumnFamily.geometric (LevelQuery.cells D)) := by
  have h : Seq [ColumnFamily.geometric] ColumnFamily.geometric := Seq.top
  have s := (Seq.mp.liftTree SegmentWindow.derive).mp h.first
  have a : Seq [ColumnFamily.geometric] (LevelQuery.cells D) := by
    apply Seq.obtainEx s _ (fr (by decide +kernel)) (by decide +kernel)
    exact Seq.top.second.first.first
  exact a.intro.proof

private def introduce : Tree (imp common generators) := by
  let Γ := [admissible,common]
  have h : Seq Γ common := Seq.top.weak
  have a : Seq Γ admissible := Seq.top
  have l := (Seq.mp.liftTree cells).mp h.first.first
  have z : Seq Γ (ex I (ex g genFacts)) :=
    ((((Seq.mp.liftTree TraceIdentity.derive).mp l).mp h.second.first).mp
      a.first).mp a.second
  have d : Seq Γ (ex I (ex g live)) := by
    apply Seq.obtainEx z _ (fr (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    have w : Seq (genFacts::ex g genFacts::Γ) genFacts := Seq.top
    exact Seq.witness I (Seq.witness g
      (((Seq.mp.liftTree forIdentity).mp h.weak.weak).mp w))
  exact d.intro.intro.proof

private def getRows : Tree (imp geometric (imp TraceCarrier.law RowSeparation.output)) := by
  let Γ := [TraceCarrier.law,geometric]
  have g0 : Seq Γ geometric := Seq.top.weak
  have h : Seq Γ TraceCarrier.law := Seq.top
  have s := (Seq.mp.liftTree SegmentWindow.derive).mp g0.first.first
  have d : Seq Γ RowSeparation.output := by
    apply Seq.obtainEx s _ (fr (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree RowSeparation.derive).mp
      (Seq.pair Seq.top.second.first (Seq.pair h.weak
        (Seq.pair g0.first.second.weak g0.second.weak)))
  exact d.intro.intro.proof

private def build : Tree (imp geometric (imp TraceCarrier.law (ex table implementation))) := by
  let Γ := [TraceCarrier.law,geometric]
  have h : Seq Γ geometric := Seq.top.weak
  have a : Seq Γ TraceCarrier.law := Seq.top
  have r := ((Seq.mp.liftTree getRows).mp h).mp a
  have d : Seq Γ (ex table implementation) := by
    apply Seq.obtainEx r.second _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := RowEquation.law::Γ
    have u : Seq Δ RowEquation.result :=
      ((Seq.mp.liftTree RowEquation.derive).mp Seq.top).mp r.first.weak
    have c : Seq Δ common := Seq.pair h.weak (Seq.pair a.weak u)
    exact Seq.witness table (Seq.pair u ((Seq.mp.liftTree introduce).mp c))
  exact d.intro.intro.proof

def derive : Tree (imp geometric built) := by
  have h : Seq [geometric] geometric := Seq.top
  have v := (Seq.mp.liftTree ColumnFamily.carrierExists).mp h.first.first
  have t : Seq [geometric] built := by
    apply Seq.obtainEx v _ (fr (by decide +kernel)) (by decide +kernel)
    have a : Seq [TraceCarrier.law,geometric] TraceCarrier.law := Seq.top
    exact Seq.witness carrier (Seq.pair a (((Seq.mp.liftTree build).mp h.weak).mp a))
  exact t.intro.proof

def tape : Checked (imp geometric built) := compile derive
#check tape
#print axioms tape
end LTF.C.Hilbert.RankTable
