import LTF.UG2.Layers
import LTF.UG2.Relation

/-! First separation for the curried product. All coordinates of a row,
including every potential answer, are bounded by the third power of D.
The row itself lies in the third power of that common bound. -/
namespace LTF.UG2.Rows
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Stage (elt)
open Descent (edge)
open RankRule (sub)
open Bounds (layers fresh)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def small (s : Nat) := all 112 (imp (Height.clean 112) (mem 112 s))

def collection : Tree (ex 60 (small 60)) := by
  have t : Seq [] (ex 61 (ex 62 (ex 63 (layers 30 61 62 63)))) :=
    (Seq.mp.liftTree (Tree.generalize 60 Bounds.tower)).inst 30 (by decide)
  have e : Seq [] (ex 60 (ex 61 (ex 62 (layers 30 60 61 62)))) :=
    Alpha.convert t (by decide)
  let a := layers 30 60 61 62
  have h : Seq [a] (small 62) := (Seq.mp.liftTree Bounds.cleanBound).mp Seq.top
  have u : Seq [a] (ex 60 (small 60)) := by
    let n := all 60 (neg (small 60))
    have v : Seq [n,a] n := Seq.top
    exact Seq.deny h.weak (v.inst 62 (by decide))
  exact ((Height.unpack [60,61,62] u (by decide)).intro.mp e).proof

def entry (x y z : Nat) := conj (elt y) (acts x y z)
def describesRow (x r : Nat) :=
  all 117 (all 118 (iff (edge r 117 118) (entry x 117 118)))
def row (x r : Nat) := conj (mem r 63) (describesRow x r)
def rows := all 116 (ex 19 (row 116 19))

private theorem names : Relation.Slots (entry 116) := by
  constructor <;> first | rfl | decide

private def separate : Tree (ex 23 (Relation.separated (entry 116))) := by
  let p := Relation.matrix (entry 116) 0
  let t := all p.domain (ex p.subset p.defining)
  let f := all 0 (iff (mem 0 p.subset) (conj (mem 0 62) p))
  have s : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation p))⟩
  have u : Seq [] (ex p.subset f) := s.inst 62 (by decide)
  have a : Seq [f] f := Seq.top
  have q : Seq [f] (iff (mem 16 p.subset)
      (conj (mem 16 62) (Relation.matrix (entry 116) 16))) := a.inst 16 (by decide)
  have r : Seq [f] (ex 23 (Relation.separated (entry 116))) := by
    let n := all 23 (neg (Relation.separated (entry 116)))
    have h : Seq [n,f] n := Seq.top
    exact Seq.deny (Seq.gen 16 q (fresh (by decide))).weak (h.inst p.subset (by decide))
  exact (Seq.obtainEx u r (fresh (by decide)) (by decide)).proof

private def seed := conj traces (small 60)

private def bounded : Rule seed (Relation.bounded (entry 116)) := by
  let Γ := [entry 116 110 112,seed]
  have h : Seq Γ seed := Seq.top.weak
  have d : Seq Γ (entry 116 110 112) := Seq.top
  have c : Seq Γ (imp (Height.clean 110) (mem 110 60)) := h.second.inst 110 (by decide)
  have a := c.mp (h.first.spec.first.mp d.first).first
  have b := h.second.spec.mp d.second.first
  exact (Seq.gen 110 (Seq.gen 112 (Seq.pair a b).intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def powers := layers 60 61 62 63

private def takeRow : Seq [powers,seed] (ex 19 (row 116 19)) := by
  let Γ := [powers,seed]
  have s : Seq Γ powers := Seq.top
  have a := Seq.pair s.first s.second.first
  have b : Seq Γ (Relation.bounded (entry 116)) := (Seq.mp.liftTree bounded).mp Seq.top.weak
  have d := (Seq.mp.liftTree (Relation.boundedGraph names separate)).mp (Seq.pair a b)
  apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
  let Δ := conj (sub 23 62) (Relation.exactGraph (entry 116)) :: Γ
  have h : Seq Δ (conj (sub 23 62) (Relation.exactGraph (entry 116))) := Seq.top
  have k : Seq Δ (imp (sub 23 62) (mem 23 63)) := s.second.second.weak.inst 23 (by decide)
  have l : Seq Δ (all 112 (iff (edge 23 117 112) (entry 116 117 112))) :=
    h.second.inst 117 (by decide)
  have m : Seq Δ (iff (edge 23 117 118) (entry 116 117 118)) := l.inst 118 (by decide)
  have z : Seq Δ (row 116 23) := Seq.pair (k.mp h.first)
    (Seq.gen 117 (Seq.gen 118 m (fresh (by decide))) (fresh (by decide)))
  let n := all 19 (neg (row 116 19))
  have t : Seq (n::Δ) n := Seq.top
  exact Seq.deny z.weak (t.inst 23 (by decide))

/-- The common set in slot 63 is chosen before the left argument.
No choice of representatives or functionality hypothesis occurs here. -/
def supply : Rule traces (ex 63 rows) := by
  have h : Seq [powers,seed] (ex 63 rows) :=
    Seq.witness 63 (Seq.gen 116 takeRow (fresh (by decide)))
  have k := (Height.unpack [61,62,63] h (by decide)).intro.mp (Seq.mp.liftTree Bounds.tower)
  have r : Seq [small 60,traces] (ex 63 rows) :=
    (Seq.mp.liftTree k.intro.proof).mp (Seq.pair Seq.top.weak Seq.top)
  exact (Seq.obtainEx (Seq.mp.liftTree collection) r (fresh (by decide)) (by decide)).intro.proof

end LTF.UG2.Rows
