import LTF.UG4.CutGraph
import LTF.C.PairExt

/-! A common bound for the rank coordinates.  Separate the generator
on the very same rank square.  Every element of that square then occurs
as a first coordinate in the already chosen relation of segments. -/

namespace LTF.UG4.Cuts
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Ordered (op)
open Stage (g elt)
open Height (D segments)
open LTF.U1.Junk (clearSlots)
set_option maxRecDepth 4096

open LTF.U1.Junk (over)
open RankRule (sub)
open Restriction (unordered)

def localTest (t : Nat) := ex 104 (ex 105 (conj (op t 104 105)
  (conj (mem 104 112) (mem 105 112))))
def window := all 0 (iff (mem 0 125) (conj (mem 0 g) (localTest 0)))
def inLevel := conj (mem 102 112) (mem 103 112)

private def separateWindow : Tree (ex 125 window) := by
  let p := localTest 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 g) p)))) := h.inst g (by decide)
  exact (renameEx z (b := 125) (q := window) (by decide) (by rfl) (by decide)).proof

private def membership : Rule (op 16 102 103) (iff (localTest 16) inLevel) := by
  have idp : Seq [] (imp (op 16 104 105) (imp (op 16 102 103)
      (conj (eq 104 102) (eq 105 103)))) :=
    ((((inj.inst 16 (by decide)).inst 104 (by decide)).inst 105
      (by decide)).inst 102 (by decide)).inst 103 (by decide)
  let Γ := [op 16 102 103]
  have h : Seq Γ (imp (localTest 16) inLevel) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let z := conj (op 16 104 105) (conj (mem 104 112) (mem 105 112))
    let Δ := z::ex 105 z::localTest 16::Γ
    have u : Seq Δ z := Seq.top
    have e := ((Seq.mp.liftTree idp.proof).mp u.first).mp Seq.top.weak.weak.weak
    exact Seq.pair (eqMove e.first u.second.first rfl) (eqMove e.second u.second.second rfl)
  have j : Seq Γ (imp inLevel (localTest 16)) := by
    apply Seq.intro
    have m : Seq (inLevel::Γ) inLevel := Seq.top
    exact Alpha.convert (Seq.witness 102 (Seq.witness 103 (Seq.pair Seq.top.weak m))) (by decide)
  exact (Seq.pair h j).intro.proof

private def readWindow : Rule window (all 102 (all 103
    (iff (edge 125 102 103) (conj inLevel (edge g 102 103))))) := by
  let Γ := [window]
  have w : Seq Γ window := Seq.top
  have a : Seq Γ (iff (mem 16 125) (conj (mem 16 g) (localTest 16))) :=
    w.inst 16 (by decide)
  have k : Seq [] (iff (EntryCanon.query 125 102 103) (edge 125 102 103)) :=
    ((can.inst 125 (by decide)).inst 102 (by decide)).inst 103 (by decide)
  have l : Seq [] (iff (EntryCanon.query g 102 103) (edge g 102 103)) :=
    ((can.inst g (by decide)).inst 102 (by decide)).inst 103 (by decide)
  have c := Seq.mp.liftTree (Δ := Γ) k.proof
  have d := Seq.mp.liftTree (Δ := Γ) l.proof
  have f : Seq Γ (imp (edge 125 102 103) (conj inLevel (edge g 102 103))) := by
    apply Seq.intro
    apply Seq.obtainEx (c.second.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 16 125) (op 16 102 103)
    have t : Seq (z::edge 125 102 103::Γ) z := Seq.top
    have h := a.first.weak.weak.mp t.first
    exact Seq.pair (((Seq.mp.liftTree membership).mp t.second).first.mp h.second)
      (d.first.weak.weak.mp (Seq.witness 16 (Seq.pair h.first t.second)))
  have v : Seq Γ (imp (conj inLevel (edge g 102 103)) (edge 125 102 103)) := by
    apply Seq.intro
    apply c.first.weak.mp
    let p := conj inLevel (edge g 102 103)
    have m : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (d.second.weak.mp m.second) _ (clearSlots (by decide)) (by decide)
    have t : Seq (conj (mem 16 g) (op 16 102 103)::p::Γ)
      (conj (mem 16 g) (op 16 102 103)) := Seq.top
    have u := ((Seq.mp.liftTree membership).mp t.second).second.mp m.first.weak
    exact Seq.witness 16 (Seq.pair (a.second.weak.weak.mp (Seq.pair t.first u)) t.second)
  exact (Seq.gen 102 (Seq.gen 103 (Seq.pair f v)
    (clearSlots (by decide))) (clearSlots (by decide))).intro.proof

def cutGenerator : Rule (Height.clean g) (ex 125 (piece g 112 125)) := by
  let Γ := [window,Height.clean g]
  have w : Seq Γ window := Seq.top
  have h : Seq Γ (Height.clean g) := Seq.top.weak
  have k : Seq Γ (Height.clean 125) :=
    Seq.gen 0 (Seq.intro (h.spec.weak.mp (w.spec.first.weak.mp Seq.top).first))
      (clearSlots (by decide))
  have t : Seq Γ (iff (Height.cell 125) (conj (Height.inSquare 112) (Height.cell g))) :=
    (((Seq.mp.liftTree readWindow).mp w).inst 15 (by decide)).inst 16 (by decide)
  have p : Seq Γ (piece g 112 125) :=
    Seq.pair k (Seq.gen 15 (Seq.gen 16 (Seq.intro t.weak) (clearSlots (by decide)))
      (clearSlots (by decide)))
  exact (Seq.obtainEx (Seq.mp.liftTree (Δ := [Height.clean g]) separateWindow)
    (Seq.witness 125 p) (clearSlots (by decide)) (by decide)).intro.proof

def twice := conj (over segments 72) (over 72 73)

private def readFirst : Rule twice (imp (edge segments 124 125) (mem 124 73)) := by
  let Γ := [edge segments 124 125,twice]
  have h : Seq Γ twice := Seq.top.weak
  have a : Seq Γ (imp (mem 7 segments) (imp (mem 8 7) (mem 8 72))) :=
    (h.first.inst 8 (by decide)).inst 7 (by decide)
  have b : Seq Γ (imp (mem 8 72) (imp (mem 124 8) (mem 124 73))) :=
    (h.second.inst 124 (by decide)).inst 8 (by decide)
  have v : Seq Γ (mem 124 73) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let u := conj (mem 7 segments) (Lift.ordered 7 124 125)
    have m : Seq (u::Γ) u := Seq.top
    apply Seq.obtainEx m.second _ (clearSlots (by decide)) (by decide)
    let z := conj (unordered 9 124 125 11) (unordered 7 8 9 12)
    let p := conj (singleton 8 124 10) (ex 9 z)
    have w : Seq (p::u::Γ) p := Seq.top
    have l : Seq (p::u::Γ) (iff (mem 124 8) (eq 124 124)) := w.first.inst 124 (by decide)
    apply Seq.obtainEx w.second _ (clearSlots (by decide)) (by decide)
    have y : Seq (z::p::u::Γ) z := Seq.top
    have t : Seq (z::p::u::Γ) (iff (mem 8 7) (imp (neg (eq 8 8)) (eq 8 9))) :=
      y.second.inst 8 (by decide)
    have s := t.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top))
    have i := (a.weak.weak.weak.mp m.first.weak.weak).mp s
    exact (b.weak.weak.weak.mp i).mp (l.second.weak.mp (Seq.ax (.refl 124)))
  exact v.intro.intro.proof

def layerBound : Rule premise (imp twice (imp (layer 128 112) (sub 112 73))) := by
  let Γ := [mem 124 112,layer 128 112,twice,premise]
  have p : Seq Γ premise := Seq.top.weak.weak.weak
  have m : Seq Γ (mem 124 73) := by
    apply Seq.obtainEx ((Seq.mp.liftTree cutGenerator).mp p.second)
      _ (clearSlots (by decide)) (by decide)
    let Δ := piece g 112 125::Γ
    have h : Seq Δ (pieceAt g 112 125) := Seq.witness 128 (Seq.pair Seq.top.weak.weak Seq.top)
    let n := all 126 (neg (conj (pieceAt g 126 125) (mem 124 126)))
    have a : Seq (n::Δ) n := Seq.top
    have b : Seq (n::Δ) (neg (conj (pieceAt g 112 125) (mem 124 112))) :=
      a.inst 112 (by decide)
    have e := p.first.spec.spec.second.weak.mp (Seq.deny (Seq.pair h.weak Seq.top.weak.weak) b)
    exact ((Seq.mp.liftTree readFirst).mp Seq.top.weak.weak.weak).mp e
  have u := Seq.gen 124 m.intro (clearSlots (by decide))
  have v : Seq [layer 128 112,twice,premise] (sub 112 73) :=
    Seq.gen 16 (u.inst 16 (by decide)) (clearSlots (by decide))
  exact v.intro.intro.intro.proof

end LTF.UG4.Cuts


/-! Cartesian envelopes are needed only as bounds.  They need not be
canonical graphs, because both graph definitions use Separation. -/

namespace LTF.UG4.Cuts
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Ordered (op)
open Stage (g elt)
open Height (D segments)
open LTF.U1.Junk (clearSlots)
set_option maxRecDepth 4096

open LTF.U1.Junk (over)
open RankRule (sub)
open Restriction (unordered)
open PairEnvelope (cover)

def rect (a b c : Nat) := all 37 (all 38 (imp (conj (mem 37 a) (mem 38 b))
  (EntryCanon.query c 37 38)))

private def makePair : Tree (ex 34 (op 34 37 38)) := by
  have a : Seq [] (ex 17 (unordered 17 37 37 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 37 (by decide)).inst 37 (by decide)) (by decide)
  have b : Seq [] (ex 18 (unordered 18 37 38 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 37 (by decide)).inst 38 (by decide)) (by decide)
  have c : Seq [] (ex 34 (unordered 34 17 18 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 17 (by decide)).inst 18 (by decide)) (by decide)
  have d : Seq [] (ex 34 (op 34 37 38)) := by
    apply Seq.obtainEx a _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak _ (clearSlots (by decide)) (by decide)
    exact Seq.witness 34 (Seq.witness 17 (Seq.witness 18
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

def powerset : Seq [] (all 60 (ex 61 (cover 60 61))) := by
  let p := all 55 (iff (mem 55 61) (sub 55 60))
  have d : Seq [] (ex 61 p) := Alpha.convert ((Seq.ax .power).inst 60 (by decide)) (by decide)
  have h : Seq [p] p := Seq.top
  have k := Seq.gen 55 h.spec.second (clearSlots (by decide))
  exact Seq.gen 60 (Seq.obtainEx d (Seq.witness 61 k)
    (clearSlots (by decide)) (by decide)) (by simp [Fresh])

def rectangle : Seq [] (all 63 (all 64 (ex 62 (rect 63 64 62)))) := by
  let t := unordered 65 63 64 66
  have p : Seq [] (ex 65 t) :=
    Alpha.convert (((Seq.ax .pair).inst 63 (by decide)).inst 64 (by decide)) (by decide)
  have b : Seq [] (all 68 (ex 60 (over 68 60))) :=
    Alpha.convert (Seq.mp.liftTree Junk.bound) (by decide)
  have a : Seq [] (ex 60 (over 65 60)) := b.inst 65 (by decide)
  have pc : Seq [] (all 60 (ex 62 (cover 60 62))) := Alpha.convert powerset (by decide)
  have c : Seq [] (ex 62 (cover 61 62)) := pc.inst 61 (by decide)
  let Γ := [cover 61 62,cover 60 61,over 65 60,t]
  let Δ := conj (mem 37 63) (mem 38 64)::Γ
  have i : Seq Δ t := Seq.top.weak.weak.weak.weak
  have j : Seq Δ (over 65 60) := Seq.top.weak.weak.weak
  have l : Seq Δ (iff (mem 63 65) (imp (neg (eq 63 63)) (eq 63 64))) := i.inst 63 (by decide)
  have r : Seq Δ (iff (mem 64 65) (imp (neg (eq 64 63)) (eq 64 64))) := i.inst 64 (by decide)
  have u : Seq Δ (imp (mem 63 65) (imp (mem 37 63) (mem 37 60))) :=
    (j.inst 37 (by decide)).inst 63 (by decide)
  have v : Seq Δ (imp (mem 64 65) (imp (mem 38 64) (mem 38 60))) :=
    (j.inst 38 (by decide)).inst 64 (by decide)
  have x := (u.mp (l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 63)) Seq.top)))).mp Seq.top.first
  have y := (v.mp (r.second.mp (Seq.intro (Seq.ax (.refl 64))))).mp Seq.top.second
  have h : Seq Δ (EntryCanon.query 62 37 38) := by
    apply Seq.obtainEx (Seq.mp.liftTree makePair) _ (clearSlots (by decide)) (by decide)
    have m : Seq (op 34 37 38::Δ) (conj (cover 60 61) (cover 61 62)) :=
      Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
    have f := (((Seq.mp.liftTree PairEnvelope.boundPair).mp m).mp (Seq.pair x.weak y.weak)).mp Seq.top
    exact Alpha.convert (Seq.witness 34 (Seq.pair f Seq.top)) (by decide)
  have z : Seq Γ (rect 63 64 62) := Seq.gen 37
    (Seq.gen 38 h.intro (clearSlots (by decide))) (clearSlots (by decide))
  apply Seq.gen 63 _ (by simp [Fresh])
  apply Seq.gen 64 _ (by simp [Fresh])
  apply Seq.obtainEx p _ (clearSlots (by decide)) (by decide)
  apply Seq.obtainEx a.weak _ (clearSlots (by decide)) (by decide)
  apply Seq.obtainEx powerset.spec.weak.weak _ (clearSlots (by decide)) (by decide)
  exact Seq.obtainEx c.weak.weak.weak (Seq.witness 62 z) (clearSlots (by decide)) (by decide)

def smallTrace : Rule (rect D D 74) (imp (Height.clean 113) (sub 113 74)) := by
  let Γ := [mem 13 113,Height.clean 113,rect D D 74]
  have a : Seq Γ (Height.clean 113) := Seq.top.weak
  have h : Seq Γ (imp (mem 13 113) (Height.keep 13)) := a.inst 13 (by decide)
  have k : Seq [] (iff (EntryCanon.query 74 37 38) (edge 74 37 38)) :=
    ((can.inst 74 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have r : Seq Γ (rect D D 74) := Seq.top.weak.weak
  have s : Seq Γ (imp (Height.inSquare D) (Height.cell 74)) := by
    have i := Seq.intro ((Seq.mp.liftTree k.proof).first.weak.mp (r.spec.spec.weak.mp Seq.top))
    have g' := Seq.gen 37 (Seq.gen 38 i (clearSlots (by decide))) (clearSlots (by decide))
    exact (g'.inst 15 (by decide)).inst 16 (by decide)
  have d : Seq Γ (mem 13 74) := by
    apply Seq.obtainEx (h.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let f := conj (Height.inSquare D) (Height.pairAt 13)
    have q : Seq (f::ex 16 f::Γ) f := Seq.top
    apply Seq.obtainEx (s.weak.weak.mp q.first) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 7 74) (Height.pairAt 7)
    have x : Seq (z::f::ex 16 f::Γ) z := Seq.top
    have e := ((Seq.mp.liftTree PairExt.unique).mp x.second).mp q.second.weak
    exact eqMove e x.first rfl
  have u := Seq.gen 13 d.intro (clearSlots (by decide))
  have v : Seq [Height.clean 113,rect D D 74] (sub 113 74) :=
    Seq.gen 16 (u.inst 16 (by decide)) (clearSlots (by decide))
  exact v.intro.intro.proof

def boundsContext := [rect 75 76 70,cover 74 76,cover 73 75,rect D D 74,
  over 72 73,over segments 72,premise]

private def allPieces : Seq boundsContext (all 110 innerBound) := by
  let Γ := inside 110 112 113::boundsContext
  have p : Seq Γ premise := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have h : Seq Γ twice := Seq.pair Seq.top.weak.weak.weak.weak.weak.weak
    Seq.top.weak.weak.weak.weak.weak
  have l : Seq Γ (cover 73 75) := Seq.top.weak.weak.weak
  have r : Seq Γ (cover 74 76) := Seq.top.weak.weak
  have y : Seq Γ (rect D D 74) := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (rect 75 76 70) := Seq.top.weak
  have a : Seq Γ (imp (sub 112 73) (mem 112 75)) := l.inst 112 (by decide)
  have b : Seq Γ (imp (sub 113 74) (mem 113 76)) := r.inst 113 (by decide)
  have c : Seq Γ (imp (conj (mem 112 75) (mem 113 76)) (EntryCanon.query 70 112 113)) :=
    (m.inst 112 (by decide)).inst 113 (by decide)
  have d : Seq Γ (EntryCanon.query 70 112 113) := by
    have w : Seq Γ (inside 110 112 113) := Seq.top
    apply Seq.obtainEx w _ (clearSlots (by decide)) (by decide)
    let z := conj (layer 128 112) (piece 110 112 113)
    have t : Seq (z::Γ) z := Seq.top
    have i := (((Seq.mp.liftTree layerBound).mp p.weak).mp h.weak).mp t.first
    have j := ((Seq.mp.liftTree smallTrace).mp y.weak).mp t.second.first
    exact c.weak.mp (Seq.pair (a.weak.mp i) (b.weak.mp j))
  exact Seq.gen 110 (Seq.gen 112 (Seq.gen 113 d.intro (clearSlots (by decide)))
    (clearSlots (by decide))) (clearSlots (by decide))

private def allRows : Rule (cover 70 77) (imp (rect Stage.carrier 77 71) outerBound) := by
  let Γ := [outside 110 111,rect Stage.carrier 77 71,cover 70 77]
  have h : Seq Γ (outside 110 111) := Seq.top
  have r : Seq Γ (rect Stage.carrier 77 71) := Seq.top.weak
  have p : Seq Γ (cover 70 77) := Seq.top.weak.weak
  have a : Seq Γ (imp (sub 111 70) (mem 111 77)) := p.inst 111 (by decide)
  have b : Seq Γ (imp (conj (elt 110) (mem 111 77)) (EntryCanon.query 71 110 111)) :=
    (r.inst 110 (by decide)).inst 111 (by decide)
  have k := Seq.gen 0 (Seq.intro (h.second.spec.first.weak.mp Seq.top).first)
    (clearSlots (by decide))
  have s : Seq Γ (sub 111 70) := Seq.gen 16 (k.inst 16 (by decide)) (clearSlots (by decide))
  have d := b.mp (Seq.pair h.first (a.mp s))
  exact (Seq.gen 110 (Seq.gen 111 d.intro (clearSlots (by decide)))
    (clearSlots (by decide))).intro.intro.proof

def build : Rule premise envelopes := by
  have u : Seq [] (all 60 (ex 65 (over 60 65))) := ⟨Junk.bound⟩
  have a : Seq [] (ex 72 (over segments 72)) :=
    Alpha.convert (u.inst segments (by decide)) (by decide)
  have b : Seq [] (ex 73 (over 72 73)) := Alpha.convert (u.inst 72 (by decide)) (by decide)
  have c : Seq [] (ex 74 (rect D D 74)) :=
    Alpha.convert ((rectangle.inst D (by decide)).inst D (by decide)) (by decide)
  have d : Seq [] (ex 75 (cover 73 75)) := Alpha.convert (powerset.inst 73 (by decide)) (by decide)
  have e : Seq [] (ex 76 (cover 74 76)) := Alpha.convert (powerset.inst 74 (by decide)) (by decide)
  have f : Seq [] (ex 70 (rect 75 76 70)) :=
    Alpha.convert ((rectangle.inst 75 (by decide)).inst 76 (by decide)) (by decide)
  have i : Seq [] (ex 77 (cover 70 77)) := Alpha.convert (powerset.inst 70 (by decide)) (by decide)
  have j : Seq [] (ex 71 (rect Stage.carrier 77 71)) :=
    Alpha.convert ((rectangle.inst Stage.carrier (by decide)).inst 77 (by decide)) (by decide)
  have z : Seq [premise] envelopes := by
    apply Seq.obtainEx a.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx b.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx d.weak.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx e.weak.weak.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx f.weak.weak.weak.weak.weak.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree i.proof) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree j.proof) _ (clearSlots (by decide)) (by decide)
    let Γ := rect Stage.carrier 77 71::cover 70 77::boundsContext
    have k : Seq Γ outerBound := ((Seq.mp.liftTree allRows).mp Seq.top.weak).mp Seq.top
    exact Seq.witness 70 (Seq.witness 71 (Seq.pair allPieces.weak.weak k))
  exact z.intro.proof

/-- G38. Both bounds and both separations are constructed in pure ZF. -/
def cutRows : Rule powers (ex Diagonal.cuts system) := assemble build

#check cutRows
#print axioms cutRows

end LTF.UG4.Cuts
