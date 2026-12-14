import LTF.UG4.PairSize
import LTF.UG4.Restriction

/-! The segment witness is retained in both directions. In particular,
the queried pair and its membership in the image use one image set. -/
namespace LTF.UG4
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open LTF.U1.Geometry (powers system carrierData law acts fullRow pieceAt)
open Descent (edge)
open Prefix (fresh)
set_option maxRecDepth 8192

namespace Action
def square := conj (mem 17 31) (mem 17 31)
def point := Lift.ordered 46 17 17
def visible := conj (pieceAt 13 31 32) (conj square (conj point (edge 50 32 46)))
def query := Height.block [31,32,46] visible
def target := Diagonal.block (Diagonal.hit 17)
def read := imp (conj (mem 32 30) (mem 46 30))
  (iff (edge 50 32 46) (ex 33 (conj (edge 53 32 33) (mem 46 33))))
def forwardRow := all 31 (all 32 (imp (pieceAt 13 31 32) Diagonal.seg))
def generator := conj (Height.clean 50) (Height.describes 30 50 53)
def localRead : Rule generator read := by
  have h : Seq [generator] generator := Seq.top
  have u : Seq [generator] (imp (conj (mem 32 30) (mem 46 30))
      (iff (edge 50 32 46) (ex 18 (conj (edge 53 32 18) (mem 46 18))))) :=
    (h.second.inst 32 (by decide)).inst 46 (by decide)
  exact (Alpha.convert u (q := read) (by decide)).intro.proof

def seen := conj (edge 53 32 33) (mem 46 33)
def fwd := conj generator forwardRow
def reach : Rule fwd (imp query target) := by
  let Γ := [visible,fwd]
  have h : Seq Γ fwd := Seq.top.weak
  have v : Seq Γ visible := Seq.top
  have f : Seq Γ (imp (Height.clean 50) (imp (edge 50 32 46) (Visible.rect 32 46))) :=
    (((Seq.mp.liftTree Visible.every).inst 50 (by decide)).inst 32 (by decide)).inst 46 (by decide)
  have b := (f.mp h.first.first).mp v.second.second.second
  have g := (((Seq.mp.liftTree localRead).mp h.first).mp b).first.mp v.second.second.second
  have s := h.second.spec.spec.mp v.first
  have a : Seq (seen::Γ) seen := Seq.top
  have e : Seq (seen::Γ) (edge 33 17 17) :=
    Alpha.convert (Seq.witness 46 (Seq.pair a.second v.second.second.first.weak)) (by decide)
  have t : Seq (seen::Γ) target := Seq.witness 31 (Seq.witness 32 (Seq.witness 33
    (Seq.pair v.second.first.first.weak (Seq.pair (Seq.pair s.weak a.first) e))))
  have u := Seq.obtainEx g t (fresh (by decide +kernel)) (by decide)
  exact (Height.unpack [31,32,46] u (by decide +kernel)).intro.intro.proof

def size := imp (pieceAt 13 31 32) Comparison.inside
def sized : Rule Comparison.topLevel size := by
  have h : Seq [Segments.body,Comparison.topLevel] Segments.body := Seq.top
  have d := ((Seq.mp.liftTree Comparison.read128).mp Seq.top.weak).mp h.first
  exact (Height.unpack [128] d (by decide +kernel)).intro.intro.proof

def backRow := imp Diagonal.seg (pieceAt 13 31 32)
def reverseRow : Rule Segments.reading (all 13 (all 31 (all 32 backRow))) := by
  have h : Seq [Diagonal.seg,Segments.reading] Segments.reading := Seq.top.weak
  have d := (h.spec.spec.spec.mp Seq.top).second.intro
  have v := Seq.gen 32 d (fresh (by decide +kernel))
  exact (Seq.gen 13 (Seq.gen 31 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def sizeLaw := all 31 (all 17 (all 46 PairSize.result))
def pairSize : Rule Slice.closure sizeLaw := by
  have d : Seq [Slice.closure] PairSize.result := ⟨PairSize.derive⟩
  have a := Seq.gen 46 d (fresh (by decide))
  exact (Seq.gen 31 (Seq.gen 17 a (fresh (by decide))) (fresh (by decide))).intro.proof

def bounds := conj Comparison.topLevel (conj sizeLaw
  (all 32 (all 33 (imp (edge 53 32 33) (mem 32 30)))))
def backward := conj generator (conj (all 31 (all 32 backRow)) bounds)
def needed := conj (mem 17 30) query
def item := conj (mem 46 33) point
def ctx := [Diagonal.hit 17,backward]

private def recover : Seq (item::ctx) needed := by
  have h : Seq ctx backward := Seq.top.weak
  have a : Seq ctx (Diagonal.hit 17) := Seq.top
  have i : Seq (item::ctx) item := Seq.top
  have b := h.second.second
  have s := h.second.first.spec.spec.mp a.second.first.first
  have k := ((Seq.mp.liftTree sized).mp b.first).mp s
  have m : Seq ctx (imp (mem 17 31) (mem 17 30)) := k.second.inst 17 (by decide)
  have v := b.second.second.spec.spec.mp a.second.first.second
  have w := ((b.second.first.spec.spec.spec.mp k.first).mp a.first).weak.mp i.second
  have r := ((Seq.mp.liftTree localRead).mp h.first).weak.mp (Seq.pair v.weak w)
  have z := r.second.mp (Seq.witness 33 (Seq.pair a.second.first.second.weak i.first))
  have p : Seq (item::ctx) visible :=
    Seq.pair s.weak (Seq.pair (Seq.pair a.first.weak a.first.weak) (Seq.pair i.second z))
  exact Seq.pair (m.mp a.first).weak (Seq.witness 31 (Seq.witness 32 (Seq.witness 46 p)))

def recoverHit : Rule backward (imp target needed) := by
  have a : Seq ctx (Diagonal.hit 17) := Seq.top
  have v : Seq ctx (ex 46 item) := Alpha.convert a.second.second (by decide)
  have d := Seq.obtainEx v recover (fresh (by decide +kernel)) (by decide)
  exact (Height.unpack [31,32,33] d (by decide +kernel)).intro.intro.proof

def value := imp (mem 17 30) (iff (edge 45 17 17) query)
def test : Rule (acts 50 13 45) value := by
  have h : Seq [acts 50 13 45] (acts 50 13 45) := Seq.top
  let s := conj (mem 17 30) (mem 17 30)
  let q := ((Geometry.query 50 13).change 15 17).change 16 17
  have a : Seq [acts 50 13 45] (imp s (iff (edge 45 17 17) q)) :=
    (h.second.inst 17 (by decide)).inst 17 (by decide)
  have x : Seq [mem 17 30,acts 50 13 45] s := Seq.pair Seq.top Seq.top
  have b : Seq [mem 17 30,acts 50 13 45] (iff (edge 45 17 17) query) :=
    (Seq.mp.liftTree (Alpha.sound 96 _ _ (by decide +kernel))).mp (a.weak.mp x)
  exact b.intro.intro.proof

def product := conj fullRow (conj (Stage.elt 50) law)
def evaluate : Rule product (all 13 (all 45 (imp (edge 54 13 45) (acts 50 13 45)))) := by
  let Γ := [edge 54 13 45,product]
  have h : Seq Γ product := Seq.top.weak
  have r : Seq Γ (iff (edge 54 13 45) (conj (Stage.elt 13) (Stage.mul 50 13 45))) :=
    (h.first.inst 13 (by decide)).inst 45 (by decide)
  have a := r.first.mp Seq.top
  have u : Seq Γ (imp (conj (Stage.elt 50) (Stage.elt 13))
      (all 112 (iff (Stage.mul 50 13 112) (acts 50 13 112)))) :=
    (h.second.second.inst 50 (by decide)).inst 13 (by decide)
  have t : Seq Γ (iff (Stage.mul 50 13 45) (acts 50 13 45)) :=
    (u.mp (Seq.pair h.second.first a.first)).inst 45 (by decide)
  have w := (t.first.mp a.second).intro
  exact (Seq.gen 13 (Seq.gen 45 w (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def data := conj (all 13 (all 45 (imp (edge 54 13 45) (acts 50 13 45))))
  (conj (all 13 (all 45 (imp (edge 54 13 45) forwardRow)))
    (conj generator (conj (all 13 (all 31 (all 32 backRow))) bounds)))

def conclude : Rule data Diagonal.action := by
  let Γ := [edge 54 13 45,data]
  have h : Seq Γ data := Seq.top.weak
  have u := h.first.spec.spec.mp Seq.top
  have a := (Seq.mp.liftTree test).mp u
  have g := h.second.second
  have p := (Seq.mp.liftTree reach).mp (Seq.pair g.first (h.second.first.spec.spec.mp Seq.top))
  have q := (Seq.mp.liftTree recoverHit).mp (Seq.pair g.first (Seq.pair g.second.first.spec g.second.second))
  have z : Seq Γ (imp (Height.clean 45) (imp (edge 45 17 17) (mem 17 30))) :=
    (Seq.mp.liftTree Visible.diag).inst 45 (by decide)
  have m := (z.mp u.first).weak.mp Seq.top
  have f := p.weak.mp ((a.weak.mp m).first.mp Seq.top)
  have n := q.weak.mp Seq.top
  have b := (a.weak.mp n.first).second.mp n.second
  have e := Seq.gen 17 (Seq.pair f.intro b.intro) (fresh (by decide +kernel))
  have t := Seq.gen 13 (Seq.gen 45 e.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Alpha.convert t (q := Diagonal.action) (by decide +kernel)).intro.proof
end Action

namespace Action
def estimate : Rule powers bounds := by
  have h : Seq [powers] powers := Seq.top
  have d := (Seq.mp.liftTree Slice.premise).mp h
  have a := (Seq.mp.liftTree Comparison.upper).mp d
  have b := (Seq.mp.liftTree (cut Slice.closedLevel pairSize)).mp d
  have c := (Seq.mp.liftTree (cut Common.typed Common.domain)).mp h
  have e : Seq [powers] (all 32 (all 33 (imp (edge 53 32 33) (mem 32 30)))) :=
    Alpha.convert c (by decide)
  exact (Seq.pair a (Seq.pair b e)).intro.proof

def useRows : Rule Common.rowData (all 13 (all 45 (imp (edge 54 13 45) forwardRow))) := by
  have h : Seq [Common.rowData] Common.rowData := Seq.top
  have r := (Seq.mp.liftTree Common.row).mp h
  have s : Seq [Common.rowData] (imp (edge 54 13 45) forwardRow) :=
    r.spec.inst 45 (by decide)
  exact (Seq.gen 13 (Seq.gen 45 s (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def prepare (g : Rule carrierData (Stage.elt 50)) : Rule system data := by
  have h : Seq [system] system := Seq.top
  have p := h.first
  have l := p.first.second.first
  have t : Seq [system] Geometry.products := p.first.first.first.first.first
  have c := t.first
  have e := (Seq.mp.liftTree g).mp c
  have a := (Seq.mp.liftTree evaluate).mp (Seq.pair l (Seq.pair e t.second))
  have b := (Seq.mp.liftTree useRows).mp (Seq.pair l h.second)
  have r := (Seq.mp.liftTree (cut Segments.decode reverseRow)).mp h.second.second
  have z := (Seq.mp.liftTree estimate).mp p
  have v : Seq [system] generator := c.second.second.second.second.second
  exact (Seq.pair a (Seq.pair b (Seq.pair v (Seq.pair r z)))).intro.proof
end Action

/-- G11 supplies the carrier test needed to apply the multiplication law. -/
def action (g : Rule carrierData (Stage.elt 50)) : Rule system Diagonal.action :=
  cut (Action.prepare g) Action.conclude
end LTF.UG4
