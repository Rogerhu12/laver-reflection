import LTF.UG3.Common
import LTF.UG3.Piece

/-! Equivalence between the multiplication query and the lookup through
    the representative. Both directions use the very same segment. -/
namespace LTF.UG3.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D F cell tests inSquare segments available lookup describes)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def meet := all 15 (all 16 (all 17 (imp sameSegment
  (ex 121 (conj (pieceAt 115 121 17) (inSquare 121))))))
def small := all 121 (all 122 (imp (pieceAt 115 121 122) (mem 122 D)))
def visible := all 123 (imp (Lift.ordered 123 15 16) (mem 123 D))
private def link := conj (coords 115) (conj meet (conj small (tests D visible)))
private def point := conj (inSquare D) (conj (describes D 3 F) link)

private def readBounds : Rule (conj layered (coords 115)) link := by
  let p := conj layered (coords 115)
  have h : Seq [p] p := Seq.top
  have m := ((Seq.mp.liftTree joint).mp h.first).spec.mp h.second
  have s := ((Seq.mp.liftTree pieceMem).mp h.first).spec
  have o := (Seq.mp.liftTree orderedMem).mp h.first
  exact (Seq.pair h.second (Seq.pair m (Seq.pair s o))).intro.proof

private def atLayer := conj (pieceAt 115 121 122) (inSquare 121)
private def hit := conj (pieceAt 115 121 122) (conj (inSquare 121)
  (conj (Lift.ordered 123 15 16) (edge 3 122 123)))

private def locate : Rule (coords 115) (imp atLayer (conj
    (edge segments 15 122) (edge segments 16 122))) := by
  let Γ := [atLayer,coords 115]
  have h : Seq Γ atLayer := Seq.top
  have c : Seq Γ (coords 115) := Seq.top.weak
  let p := fun i => conj (pieceAt 115 126 122) (mem i 126)
  have a : Seq Γ (iff (edge segments 15 122) (ex 126 (p 15))) :=
    (c.inst 15 (by decide)).inst 122 (by decide)
  have b : Seq Γ (iff (edge segments 16 122) (ex 126 (p 16))) :=
    (c.inst 16 (by decide)).inst 122 (by decide)
  have x : Seq Γ (ex 126 (p 15)) := by
    apply Seq.deny (Seq.pair h.first h.second.first).weak
    exact (Seq.top (p := all 126 (neg (p 15)))).inst 121 (by decide)
  have y : Seq Γ (ex 126 (p 16)) := by
    apply Seq.deny (Seq.pair h.first h.second.second).weak
    exact (Seq.top (p := all 126 (neg (p 16)))).inst 121 (by decide)
  exact (Seq.pair (a.second.mp x) (b.second.mp y)).intro.intro.proof

private def payload (s : Nat) := ex 18 (conj (conj
  (conj (edge segments 15 s) (edge segments 16 s)) (edge F s 18)) (cell 18))

private def forward : Rule point (imp (query 3 115) lookup) := by
  let Γ := [hit,point]
  have d : Seq Γ point := Seq.top.weak
  have h : Seq Γ hit := Seq.top
  have k := d.second.second
  have u := h.second.second
  have a := ((Seq.mp.liftTree locate).mp k.first).mp (Seq.pair h.first h.second.first)
  have t := k.second.second.first.spec.spec.mp h.first
  have v := (k.second.second.second.spec.spec.mp d.first).spec.mp u.first
  have f : Seq Γ (imp (conj (mem 122 D) (mem 123 D)) (iff (edge 3 122 123)
      (ex 18 (conj (edge F 122 18) (mem 123 18))))) :=
    (d.second.first.inst 122 (by decide)).inst 123 (by decide)
  have e := (f.mp (Seq.pair t v)).first.mp u.second
  have w : Seq Γ (payload 122) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    let Δ := conj (edge F 122 18) (mem 123 18)::Γ
    have b : Seq Δ (conj (edge F 122 18) (mem 123 18)) := Seq.top
    have m : Seq Δ (cell 18) := by
      apply Seq.deny (Seq.pair b.second u.first.weak).weak
      exact (Seq.top (p := all 7 (neg (conj (mem 7 18) (Height.pairAt 7))))).inst 123 (by decide)
    exact Seq.witness 18 (Seq.pair (Seq.pair a.weak b.first) m)
  have r : Seq Γ lookup := by
    apply Seq.deny w.weak
    exact (Seq.top (p := all 17 (neg (payload 17)))).inst 122 (by decide)
  exact (Height.unpack [121,122,123] r (by decide)).intro.intro.proof

private def pairIn := conj (mem 123 18) (Height.pairAt 123)
private def part := conj (pieceAt 115 121 17) (inSquare 121)
private def readBack : Rule point (imp lookup (query 3 115)) := by
  let body := conj available (cell 18)
  let Γ := [body,point]
  have d : Seq Γ point := Seq.top.weak
  have h : Seq Γ body := Seq.top
  have k := d.second.second.second
  have x := k.first.spec.spec.spec.mp h.first.first
  have y : Seq Γ (ex 123 pairIn) := Alpha.convert h.second (by decide)
  have q : Seq Γ (query 3 115) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    let Δ := pairIn::part::Γ
    have b : Seq Δ pairIn := Seq.top
    have c : Seq Δ part := Seq.top.weak
    have s : Seq Δ (imp (pieceAt 115 121 17) (mem 17 D)) :=
      k.second.first.spec.weak.weak.inst 17 (by decide)
    have v := (k.second.second.spec.spec.mp d.first).spec.weak.weak.mp b.second
    have f : Seq Δ (imp (conj (mem 17 D) (mem 123 D)) (iff (edge 3 17 123)
        (ex 18 (conj (edge F 17 18) (mem 123 18))))) :=
      (d.second.first.weak.weak.inst 17 (by decide)).inst 123 (by decide)
    have a := (f.mp (Seq.pair (s.mp c.first) v)).second.mp
      (Seq.witness 18 (Seq.pair h.first.second.weak.weak b.first))
    have r := Seq.witness 123 (Seq.pair c.first (Seq.pair c.second (Seq.pair b.second a)))
    apply Seq.witness 121
    apply Seq.deny r.weak
    exact (Seq.top (p := all 122 (neg (ex 123 hit)))).inst 17 (by decide)
  exact (Height.unpack [17,18] q (by decide)).intro.intro.proof

def queryLaw := tests D (iff (query 3 115) lookup)

private def testBoth : Rule (conj (describes D 3 F) link) queryLaw := by
  let p := conj (describes D 3 F) link
  have d : Seq [inSquare D,p] point := Seq.pair Seq.top Seq.top.weak
  have z := Seq.pair ((Seq.mp.liftTree forward).mp d) ((Seq.mp.liftTree readBack).mp d)
  exact (Seq.gen 15 (Seq.gen 16 z.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def compareQuery : Rule (conj layered (coords 115)) (imp (describes D 3 F) queryLaw) := by
  let p := conj layered (coords 115)
  have k : Seq [p] link := (Seq.mp.liftTree readBounds).mp Seq.top
  have d : Seq [describes D 3 F,p] (describes D 3 F) := Seq.top
  exact ((Seq.mp.liftTree testBoth).mp (Seq.pair d k.weak)).intro.intro.proof

end LTF.UG3.Square
