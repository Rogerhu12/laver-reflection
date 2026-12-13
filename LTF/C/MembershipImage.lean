import LTF.C.LeftUnit

/-! Right multiplication by the identity. The transfer still needed
here concerns the restricted membership relation on a single earlier
level. Only one of the two presenting levels for a common segment
is needed, because membership bounds its second coordinate. -/
namespace LTF.C.Hilbert.MembershipImage
open Formula
open Height (D F pool segments cell tests clean describes inSquare lookup)
open Descent (edge I)
open Stage (elt)
open SegmentGraph (right below)
open TraceProduct (both domainFacts)
open RankRule (sub)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def idLaw := (SegmentGraph.law segments).change right I
def cut := (SegmentGraph.segment 25 17).change right I
def segment := conj below (conj (mem 17 D) cut)
def restricted := all 15 (all 16 (iff (cell 18) (conj (mem 15 31) (mem 16 15))))
def image := conj (sub 25 31) (conj (ex 18 (edge F 17 18))
  (all 18 (imp (edge F 17 18) restricted)))
def transfer := all 24 (all 25 (all 17 (imp segment (ex 31 image))))
def valid := all F (imp (mem F pool) transfer)
def reading := conj (ex 18 (edge F 17 18))
  (all 18 (imp (edge F 17 18) (iff (cell 18) (mem 16 15))))
private def up := conj below (conj (mem 15 25) cut)
private def earlier := conj (conj (mem 15 D) (mem 17 D)) (ex 24 (ex 25 up))
private def ctx := [up,ex 25 up,earlier,both,idLaw,transfer]

private def enter : Seq ctx reading := by
  have t : Seq ctx transfer := Seq.top.weak.weak.weak.weak.weak
  have h : Seq ctx up := Seq.top
  have v : Seq ctx earlier := Seq.top.weak.weak
  have e := t.spec.spec.spec.mp (Seq.pair h.first (Seq.pair v.first.second h.second.second))
  apply Seq.obtainEx e _ (fr (by decide +kernel)) (by decide)
  have a : Seq (image::ctx) image := Seq.top
  have u : Seq (image::ctx) (imp (mem 15 25) (mem 15 31)) :=
    a.first.inst 15 (by decide)
  have m := u.mp h.second.first.weak
  have y := a.second.second.spec
  apply Seq.pair a.second.first
  apply Seq.gen 18 _ (fr (by decide +kernel))
  apply Seq.intro
  have r := (y.weak.mp Seq.top).spec.spec
  exact Seq.pair (Seq.intro (r.first.weak.mp Seq.top).second)
    (Seq.intro (r.second.weak.mp (Seq.pair m.weak.weak Seq.top)))

def read : Tree (imp transfer (imp idLaw (imp both reading))) := by
  let Γ := [both,idLaw,transfer]
  have h : Seq Γ both := Seq.top
  have l : Seq Γ idLaw := Seq.top.weak
  have a : Seq Γ earlier := l.spec.spec.first.mp h.first
  have d : Seq Γ reading := by
    apply Seq.obtainEx a.second _ (fr (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
    let w : Seq [up,ex 25 up,both,idLaw,transfer] earlier := a.weak.weak
    have p := enter.intro.intro.intro.intro.intro.intro.proof
    let Δ := [up,ex 25 up,both,idLaw,transfer]
    have t : Seq Δ transfer := Seq.top.weak.weak.weak.weak
    have z := (((Seq.mp.liftTree p).mp t).mp l.weak.weak).mp h.weak.weak
    exact ((z.mp w).mp Seq.top.weak).mp Seq.top
  exact d.intro.intro.intro.proof

private def item := conj Height.available (cell 18)
private def window := [ex 17 both,idLaw,transfer]
private def forward : Seq (mem 16 15::window) lookup := by
  have w : Seq (mem 16 15::window) (ex 17 both) := Seq.top.weak
  apply Seq.obtainEx w _ (fr (by decide +kernel)) (by decide)
  let Γ := both::mem 16 15::window
  have t : Seq Γ transfer := Seq.top.weak.weak.weak.weak
  have k := (((Seq.mp.liftTree read).mp t).mp Seq.top.weak.weak.weak).mp Seq.top
  apply Seq.obtainEx k.first _ (fr (by decide +kernel)) (by decide)
  have b : Seq (edge F 17 18::Γ) (cell 18) :=
    (k.second.spec.weak.mp Seq.top).second.mp Seq.top.weak.weak
  exact Seq.witness 17 (Seq.witness 18 (Seq.pair (Seq.pair Seq.top.weak Seq.top) b))

private def reverse : Seq (lookup::window) (mem 16 15) := by
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
  let Γ := item::ex 18 item::lookup::window
  have h : Seq Γ item := Seq.top
  have t : Seq Γ transfer := Seq.top.weak.weak.weak.weak.weak
  have k := (((Seq.mp.liftTree read).mp t).mp Seq.top.weak.weak.weak.weak).mp h.first.first
  exact (k.second.spec.mp h.first.second).first.mp h.second

def lookupLaw : Tree (imp transfer (imp idLaw (imp TraceUnit.filled
    (tests D (iff (mem 16 15) lookup)))) ) := by
  let Γ := [TraceUnit.filled,idLaw,transfer]
  have a : Seq Γ TraceUnit.filled := Seq.top
  have p := (Seq.pair forward.intro reverse.intro).intro.intro.intro.proof
  have t : Seq Γ (tests D (iff (mem 16 15) lookup)) := by
    apply Seq.gen 15 _ (fr (by decide +kernel))
    apply Seq.gen 16 _ (fr (by decide +kernel))
    apply Seq.intro
    have h : Seq (inSquare D::Γ) transfer := Seq.top.weak.weak.weak
    exact (((Seq.mp.liftTree p).mp h).mp Seq.top.weak.weak).mp (a.spec.spec.weak.mp Seq.top)
  exact t.intro.intro.intro.proof

def segmentData := conj idLaw (conj domainFacts TraceUnit.filled)
def atTrace := conj (clean 3) (conj (clean I) (conj TraceUnit.identity
  (conj (describes D 3 F) transfer)))
def product := IntrinsicProduct.mul 3 I I

def multiply : Tree (imp segmentData (imp atTrace product)) := by
  let Γ := [atTrace,segmentData]
  have a : Seq Γ atTrace := Seq.top
  have s : Seq Γ segmentData := Seq.top.weak
  have e := (((Seq.mp.liftTree lookupLaw).mp a.second.second.second.second).mp s.first).mp
    s.second.second
  have t := ((Seq.mp.liftTree TraceProduct.bridge).mp s.second.first).mp a.second.second.second.first
  have r : Seq Γ (tests D (iff (cell I) TraceProduct.act)) := by
    apply Seq.gen 15 _ (fr (by decide +kernel))
    apply Seq.gen 16 _ (fr (by decide +kernel))
    apply Seq.intro
    have i := a.second.second.first.spec.spec.weak.mp Seq.top
    have j := e.spec.spec.weak.mp Seq.top
    have k := t.spec.spec.weak.mp Seq.top
    exact Seq.pair
      (Seq.intro (k.first.weak.mp (j.first.weak.mp (i.first.weak.mp Seq.top))))
      (Seq.intro (i.second.weak.mp (j.second.weak.mp (k.second.weak.mp Seq.top))))
  have q : Seq Γ (TraceProduct.criterion 3 I) := Seq.pair a.first (Seq.pair a.second.first r)
  let p := Tree.generalize right (Tree.generalize Height.T IntrinsicProduct.coordinates)
  have l : Seq Γ (imp idLaw (iff (TraceProduct.criterion 3 I) product)) :=
    ((Seq.mp.liftTree p).inst I (by decide +kernel)).inst I (by decide +kernel)
  exact ((l.mp s.first).first.mp q).intro.intro.proof

def input := conj SegmentWindow.input (conj TraceCarrier.law (conj RowEquation.result
  (conj (conj (elt I) TraceUnit.identity) valid)))
def rightRow := all 41 (imp (elt 41) (Stage.mul 41 I I))

private def getSegments : Tree (imp SegmentWindow.input (ex segments segmentData)) := by
  have h : Seq [SegmentWindow.input] SegmentWindow.input := Seq.top
  have v := ((Seq.mp.liftTree (Tree.generalize right SegmentWindow.derive)).inst I
    (by decide +kernel)).mp h
  have d : Seq [SegmentWindow.input] (ex segments segmentData) := by
    apply Seq.obtainEx v _ (fr (by decide +kernel)) (by decide +kernel)
    let w := conj idLaw (conj domainFacts
      (conj TraceUnit.filled (SegmentCoherence.coherent.change right I)))
    have z : Seq [w,SegmentWindow.input] w := Seq.top
    exact Seq.witness segments (Seq.pair z.first (Seq.pair z.second.first z.second.second.first))
  exact d.intro.proof

def derive : Tree (imp input rightRow) := by
  let Γ := [elt 3,input]
  have h : Seq Γ input := Seq.top.weak
  have a : Seq Γ (TraceCarrier.eligible 3) := h.second.first.spec.first.mp Seq.top
  have e := h.second.second.second.first
  have b : Seq Γ (clean I) := ((h.second.first.inst I (by decide +kernel)).first.mp e.first).first
  have g := (Seq.mp.liftTree getSegments).mp h.first
  have p : Seq Γ product := by
    apply Seq.obtainEx g _ (fr (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.second.weak _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := TraceCarrier.witness 3 F::segmentData::Γ
    have y : Seq Δ (TraceCarrier.witness 3 F) := Seq.top
    have t := h.second.second.second.second.spec.weak.weak.mp y.first
    have v : Seq Δ atTrace := Seq.pair a.first.weak.weak (Seq.pair b.weak.weak
      (Seq.pair e.second.weak.weak (Seq.pair y.second t)))
    exact ((Seq.mp.liftTree multiply).mp Seq.top.weak).mp v
  have q : Seq Γ (iff (Stage.mul 3 I I) (conj (elt 3) (RowEquation.entry 3 I I))) :=
    (h.second.second.first.spec.inst I (by decide +kernel)).inst I (by decide +kernel)
  have o := q.second.mp (Seq.pair Seq.top (Seq.pair (Seq.pair e.first e.first) p))
  have u := Seq.gen 3 o.intro (fr (by decide +kernel))
  have v : Seq [input] rightRow := Alpha.convert u (by decide +kernel)
  exact v.intro.proof

def units : Tree (imp LeftUnit.firstRow (imp input Stage.units)) := by
  let Γ := [elt 41,input,LeftUnit.firstRow]
  have a : Seq Γ LeftUnit.firstRow := Seq.top.weak.weak
  have h : Seq Γ input := Seq.top.weak
  have b := (Seq.mp.liftTree derive).mp h
  have r := Seq.pair (a.spec.mp Seq.top) (b.spec.mp Seq.top)
  exact (Seq.gen 41 r.intro (fr (by decide +kernel))).intro.intro.proof

def tape : Checked (imp LeftUnit.firstRow (imp input Stage.units)) := compile units
#check tape
#print axioms tape
end LTF.C.Hilbert.MembershipImage
