import LTF.UG2.Separate
import LTF.UG2.Rows

/-! A second separation produces the curried graph. Its row parameter
is quantified over every member of the common row bound satisfying
the exact cell law. The application proof uses only this law. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule cut)
open LTF.U1.Geometry (acts traces carrierData law products)
open Stage (elt mul)
open Descent (edge)
open RankRule (sub)
open Bounds (fresh)
open Rows (entry row rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Table

private def joint := conj (sub Stage.carrier 60) (sub 63 60)
private def pair := Restriction.unordered 61 Stage.carrier 63 3
private def sum := all 2 (iff (mem 2 60) (ex 3 (conj (mem 3 61) (mem 2 3))))

/-- A single bounding set for the two coordinates of the outer graph. -/
private def together : Tree (ex 60 joint) := by
  have p : Seq [] (ex 2 (Restriction.unordered 2 Stage.carrier 63 3)) :=
    ((Seq.ax .pair).inst Stage.carrier (by decide)).inst 63 (by decide)
  have u : Seq [] (ex 61 pair) := Alpha.convert p (by decide)
  have v : Seq [] (ex 60 sum) := Alpha.convert ((Seq.ax .union).inst 61 (by decide)) (by decide)
  let Γ := [sum,pair]
  have a : Seq Γ pair := Seq.top.weak
  have b : Seq Γ sum := Seq.top
  have c : Seq Γ (iff (mem 16 60) (ex 3 (conj (mem 3 61) (mem 16 3)))) :=
    b.inst 16 (by decide)
  have h : Seq Γ (iff (mem 56 61) (imp (neg (eq 56 56)) (eq 56 63))) :=
    a.inst 56 (by decide)
  have k : Seq Γ (iff (mem 63 61) (imp (neg (eq 63 56)) (eq 63 63))) :=
    a.inst 63 (by decide)
  have l := h.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 56)) Seq.top))
  have r := k.second.mp (Seq.intro (Seq.ax (.refl 63)))
  let n := all 3 (neg (conj (mem 3 61) (mem 16 3)))
  have f : Seq Γ (sub 56 60) := by
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    apply c.second.weak.mp
    have t : Seq (n::mem 16 56::Γ) n := Seq.top
    exact Seq.deny (Seq.pair l.weak.weak Seq.top.weak) (t.inst 56 (by decide))
  have g : Seq Γ (sub 63 60) := by
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    apply c.second.weak.mp
    have t : Seq (n::mem 16 63::Γ) n := Seq.top
    exact Seq.deny (Seq.pair r.weak.weak Seq.top.weak) (t.inst 63 (by decide))
  have x : Seq [pair] (ex 60 joint) :=
    Seq.obtainEx v.weak (Seq.witness 60 (Seq.pair f g)) (fresh (by decide)) (by decide)
  exact (Seq.obtainEx u x (fresh (by decide)) (by decide)).proof

def assigned (x r : Nat) := conj (elt x) (row x r)
def lawAt (g : Nat) := all 110 (all 112 (iff (edge g 110 112) (assigned 110 112)))

private theorem names : Relation.Slots assigned := by
  constructor <;> first | rfl | decide

private def separateTable : Tree (ex 23 (Relation.separated assigned)) := by
  let f := Separate.test (Relation.matrix assigned 0) 62 23
  have a : Seq [f] f := Seq.top
  have q : Seq [f] (iff (mem 16 23)
      (conj (mem 16 62) (Relation.matrix assigned 16))) := a.inst 16 (by decide)
  have d := (Seq.gen 16 q (fresh (by decide))).intro.proof
  exact (Stage.liftEx 23 d).mp (Separate.matrixSep assigned (by decide))

private def bounded : Rule joint (Relation.bounded assigned) := by
  let Γ := [assigned 110 112,joint]
  have h : Seq Γ joint := Seq.top.weak
  have d : Seq Γ (assigned 110 112) := Seq.top
  have a : Seq Γ (imp (elt 110) (mem 110 60)) := h.first.inst 110 (by decide)
  have b : Seq Γ (imp (mem 112 63) (mem 112 60)) := h.second.inst 112 (by decide)
  have m := Seq.pair (a.mp d.first) (b.mp d.second.first)
  exact (Seq.gen 110 (Seq.gen 112 m.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def construct : Tree (ex Stage.table (lawAt Stage.table)) := by
  have r : Rule joint (ex 23 (lawAt 23)) :=
    cut bounded (Relation.exactOnly names separateTable)
  have e : Seq [] (ex 23 (lawAt 23)) :=
    Seq.obtainEx (Seq.mp.liftTree together) ⟨r⟩ (fresh (by decide)) (by decide)
  have v : Seq [lawAt 23] (ex Stage.table (lawAt Stage.table)) := by
    let n := all Stage.table (neg (lawAt Stage.table))
    have a : Seq [n,lawAt 23] n := Seq.top
    exact Seq.deny Seq.top.weak (a.inst 23 (by decide))
  exact (Seq.obtainEx e v (fresh (by decide)) (by decide)).proof

private def available := conj (elt 110) (elt 111)
private def ctx := [available,lawAt Stage.table,rows]

private def lookup {Γ : List Formula} (a : Seq Γ (row 110 19)) :
    Seq Γ (iff (edge 19 111 112) (entry 110 111 112)) := by
  have d : Seq Γ (all 118 (iff (edge 19 111 118) (entry 110 111 118))) :=
    a.second.inst 111 (by decide)
  exact d.inst 112 (by decide)

/-- In the forward direction the row comes from the actual multiplication
witness. In the reverse direction use just the row for the given input. -/
private def atCell : Seq ctx (iff (mul 110 111 112) (acts 110 111 112)) := by
  have h : Seq ctx available := Seq.top
  have g : Seq ctx (lawAt Stage.table) := Seq.top.weak
  have s : Seq ctx rows := Seq.top.weak.weak
  have a : Seq ctx (iff (edge Stage.table 110 19) (assigned 110 19)) :=
    g.spec.inst 19 (by decide)
  have e : Seq ctx (ex 19 (row 110 19)) := s.inst 110 (by decide)
  apply Seq.pair
  · apply Seq.intro
    let q := conj (edge Stage.table 110 19) (edge 19 111 112)
    apply Seq.obtainEx (Seq.top : Seq (mul 110 111 112::ctx) (ex 19 q)) _
      (fresh (by decide)) (by decide)
    have w : Seq (q::mul 110 111 112::ctx) q := Seq.top
    have r := (a.first.weak.weak.mp w.first).second
    exact ((lookup r).first.mp w.second).second
  · apply Seq.intro
    apply Seq.obtainEx e.weak _ (fresh (by decide)) (by decide)
    have w : Seq (row 110 19::acts 110 111 112::ctx) (row 110 19) := Seq.top
    have f := a.second.weak.weak.mp (Seq.pair h.first.weak.weak w)
    have b := (lookup w).second.mp (Seq.pair h.second.weak.weak Seq.top.weak)
    exact Seq.witness 19 (Seq.pair f b)

def applyRows : Rule rows (ex Stage.table law) := by
  have b := Seq.gen 112 atCell (fresh (by decide))
  have u : Seq [lawAt Stage.table,rows] law :=
    Seq.gen 110 (Seq.gen 111 b.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.obtainEx (Seq.mp.liftTree construct) (Seq.witness Stage.table u)
    (fresh (by decide)) (by decide)).intro.proof

def fromTraces : Rule traces (ex Stage.table law) := by
  have d : Seq [traces] (ex 63 rows) := ⟨Rows.supply⟩
  have v : Seq [rows,traces] (ex Stage.table law) := (Seq.mp.liftTree applyRows).mp Seq.top
  exact (Seq.obtainEx d v (fresh (by decide)) (by decide)).intro.proof

end Table

/-- G13. All answers are tested without a carrier guard. -/
def table : Rule carrierData (ex Stage.table products) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have d := (Seq.mp.liftTree Table.fromTraces).mp h.second.first
  have m : Seq [law,carrierData] products := Seq.pair h.weak Seq.top
  exact (Seq.obtainEx d (Seq.witness Stage.table m) (fresh (by decide)) (by decide)).intro.proof

end LTF.UG2
