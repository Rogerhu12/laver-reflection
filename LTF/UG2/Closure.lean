import LTF.UG2.Query
import LTF.UG2.Cover
import LTF.UG2.Segments
import LTF.UG2.Left
import LTF.UG2.GuardedDrop

/-! G14. Form the cut only once. Its presentation by K proves carrier
membership and its description by F gives the actual product. The
interpolation used here precedes the existence of the table. -/
namespace LTF.UG2.Closure
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open Descent (edge I H A)
open Stage (elt)
open Height (D K T F cut clean describes cell tests inSquare segments lookup traceData)
open LTF.UG2.Relation (fresh)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def result (x y : Nat) := ex 112 (conj (elt 112) (acts x y 112))
private def base := conj layered (conj traces (coords 41))
private def lookupLaw := tests D (iff (query 3 41) lookup)
private def traceLaw := conj (clean T) (conj (describes D T K) (tests D (iff (cell T) lookup)))

private def compute : Rule (conj traceLaw lookupLaw) (acts 3 41 T) := by
  let p := conj traceLaw lookupLaw
  have u : Seq [p] p := Seq.top
  have s : Seq [inSquare D,p] (inSquare D) := Seq.top
  have a := u.first.second.second.spec.spec.weak.mp s
  have b := u.second.spec.spec.weak.mp s
  have eqv := Seq.pair (Seq.intro (b.second.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.first.weak.mp Seq.top)))
  have r := Seq.gen 15 (Seq.gen 16 eqv.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.pair u.first.first r).intro.proof

private def admit : Rule (conj traces (conj (mem K Height.pool) traceLaw)) (elt T) := by
  let p := conj traces (conj (mem K Height.pool) traceLaw)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (iff (elt T) (conj (clean T)
      (ex 111 (conj (mem 111 Height.pool) (describes D T 111))))) :=
    h.first.inst T (by decide)
  let n := all 111 (neg (conj (mem 111 Height.pool) (describes D T 111)))
  have a : Seq [n,p] n := Seq.top
  have b := Seq.pair h.second.first h.second.second.second.first
  exact (t.second.mp (Seq.pair h.second.second.first
    (Seq.deny b.weak (a.inst K (by decide))))).intro.proof

def represented : Rule base (imp traceData (result 3 41)) := by
  let Γ := [cut.defining,traceData,base]
  have t : Seq Γ traceData := Seq.top.weak
  have h : Seq Γ base := Seq.top.weak.weak
  have d : Seq Γ traceLaw :=
    ((Seq.mp.liftTree GuardedDrop.traceFacts.intro.intro.proof).mp t).mp Seq.top
  have c := (Seq.mp.liftTree admit).mp
    (Seq.pair h.second.first (Seq.pair t.second.first d))
  have e := (Seq.mp.liftTree Query.compare).mp
    (Seq.pair h.first (Seq.pair h.second.second t.first.second))
  have a := (Seq.mp.liftTree compute).mp (Seq.pair d e)
  let n := all 112 (neg (conj (elt 112) (acts 3 41 112)))
  have y : Seq (n::Γ) n := Seq.top
  have z : Seq Γ (result 3 41) := Seq.deny (Seq.pair c a).weak (y.inst T (by decide))
  exact (Seq.obtainEx (separationAt cut) z (fresh (by decide)) (by decide)).intro.intro.proof

def origin := conj carrierData (conj Height.source (conj (elt 41) (coords 41)))
def localNames := [F,Height.V,K,Height.B]

def fromSource : Rule (conj origin (Height.block localNames traceData)) (result 3 41) := by
  let p := conj origin (Height.block localNames traceData)
  have h : Seq [p] p := Seq.top
  have c := h.first.first
  have a : Seq [p] base := Seq.pair c.first.first.first.first
    (Seq.pair c.second.first h.first.second.second.second)
  have e := (Seq.mp.liftTree represented).mp a
  exact ((Height.unpack localNames (show Seq [traceData,p] (result 3 41)
    from e.weak.mp Seq.top) (by decide)).intro.mp h.second).intro.proof

private def left : Rule (conj carrierData (elt 41)) (imp (eq 3 I) (result 3 41)) := by
  let p := conj carrierData (elt 41)
  have h : Seq [p] p := Seq.top
  have e : Seq [eq 3 I,p] (eq I 3) :=
    by
      have y : Seq [eq 3 I,p] (imp (eq 3 114) (eq I 114)) :=
        (Seq.ax (.eqChange 3 I (eq 3 114) (by decide))).mp Seq.top
      have v := Seq.gen 114 y (fresh (by decide))
      exact (v.inst 3 (by decide)).mp (Seq.ax (.refl 3))
  have a := ((Seq.mp.liftTree leftUnit).mp h.first).spec.mp h.second
  have d : Seq [eq 3 I,p] (acts 3 41 41) :=
    ((Seq.ax (.eqChange I 3 (acts I 41 41) (by decide))).mp e).mp a.weak
  let n := all 112 (neg (conj (elt 112) (acts 3 41 112)))
  have v : Seq [n,eq 3 I,p] n := Seq.top
  have r : Seq [eq 3 I,p] (result 3 41) :=
    Seq.deny (Seq.pair h.second.weak d).weak (v.inst 41 (by decide))
  exact r.intro.intro.proof

private def args := conj (elt 3) (elt 41)
private def height := conj (mem 1 A) (edge H 3 1)
private def ctx := [coords 41,height,neg (eq 3 I),args,carrierData]

def finish (interp : Rule origin (Height.block localNames traceData)) :
    Rule products onCarrier := by
  have a : Seq ctx args := Seq.top.weak.weak.weak
  have b : Seq ctx height := Seq.top.weak
  have z : Seq ctx origin := Seq.pair Seq.top.weak.weak.weak.weak (Seq.pair
    (Seq.pair b.first (Seq.pair Seq.top.weak.weak b.second)) (Seq.pair a.second Seq.top))
  have d := (Seq.mp.liftTree fromSource).mp (Seq.pair z ((Seq.mp.liftTree interp).mp z))
  let Δ := [args,carrierData]
  have h : Seq Δ carrierData := Seq.top.weak
  have v : Seq Δ args := Seq.top
  have m : Seq Δ (imp (elt 3) (ex 1 height)) := by
    have r := (Seq.mp.liftTree cover).mp h
    exact Alpha.convert (r.inst 3 (by decide)) (by decide)
  have u := ((Seq.mp.liftTree Segments.supply).mp h).spec.mp v.second
  have s : Seq (neg (eq 3 I)::Δ) (result 3 41) :=
    Seq.obtainEx (m.mp v.first).weak
      (Seq.obtainEx u.weak.weak d (fresh (by decide)) (by decide))
      (fresh (by decide)) (by decide)
  have l := (Seq.mp.liftTree left).mp (Seq.pair h v.second)
  have r : Seq Δ (result 3 41) :=
    Seq.raa (s.intro.weak.mp (Seq.deny (l.weak.weak.mp Seq.top) Seq.top.weak)) Seq.top
  have t := Seq.gen 3 (Seq.gen 41 r.intro (fresh (by decide))) (fresh (by decide))
  have f : Seq [carrierData] (imp (conj (elt 110) (elt 111)) (result 110 111)) :=
    (t.inst 110 (by decide)).inst 111 (by decide)
  have g := Seq.gen 110 (Seq.gen 111 f (fresh (by decide))) (fresh (by decide))
  exact (g.intro.weak.mp (Seq.top : Seq [products] products).first).intro.proof

end LTF.UG2.Closure
