import LTF.UG2.Window
import LTF.UG2.NestedLevels

/-! G18d. Reduce the geometric input to one representative, two levels,
and four arbitrary sets to be restricted. None of the latter need be in
the carrier, nor does the input mention product queries. -/
namespace LTF.UG2.Geometric
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D tests inSquare)
open Descent (I)
open Stage (elt mul)
open Relation (fresh)
open Agreement (wallet)

set_option maxRecDepth 8192

def localMaps := all 41 (imp (elt 41) (ex 73 Agreement.mapData))
def witness := conj Window.observations (conj Window.stage Window.moved)
def point := tests D (Height.block CommonSquare.slots witness)
def family := all 41 (imp (elt 41) (all 42 (all 43 (all 45 (all 46 point)))))
def input := conj localMaps family

def tracesLocal := all 41 (imp (elt 41) (wallet 41))
def piecesSmall := all 41 (CommonLevel.small 41)

def traceLaw : Rule localMaps tracesLocal := by
  have r : Rule (ex 73 Agreement.mapData) (wallet 41) :=
    forgetOne 73 (by decide +kernel) Agreement.fromMap
  exact underAll 41 (underImp (elt 41) r)

private def allSmall : Rule piecesSmall Window.bounds := by
  have h : Seq [piecesSmall] piecesSmall := Seq.top
  have b : Seq [piecesSmall] (CommonLevel.small 42) := h.inst 42 (by decide +kernel)
  have c : Seq [piecesSmall] (CommonLevel.small 43) := h.inst 43 (by decide +kernel)
  have d : Seq [piecesSmall] (CommonLevel.small 45) := h.inst 45 (by decide +kernel)
  have e : Seq [piecesSmall] (CommonLevel.small 46) := h.inst 46 (by decide +kernel)
  exact (Seq.pair b (Seq.pair c (Seq.pair d e))).intro.proof

def conditions := conj tracesLocal (conj piecesSmall
  (conj law (conj Distribution.typed family)))
private def externalData := conj Window.localLaws (conj Window.bounds Interchange.productsAt)
def packSlots {Γ : List Formula} {p : Formula} (d : Seq Γ p) :
    (vs : List Nat) → Seq Γ (Height.block vs p)
  | [] => d
  | i::vs => Seq.witness i (packSlots d vs)

private def bind : Rule externalData
    (imp (Height.block CommonSquare.slots witness)
      (Height.block CommonSquare.slots CommonSquare.data)) := by
  let Γ := [witness,externalData]
  have h : Seq Γ witness := Seq.top
  have a : Seq Γ externalData := Seq.top.weak
  have j : Seq Γ Window.input := Seq.pair h.first (Seq.pair a.first a.second.first)
  have k : Seq Γ Window.start := Seq.pair j (Seq.pair h.second.first a.second.second)
  have d := (Seq.mp.liftTree Window.bridge).mp (Seq.pair k h.second.second)
  exact (Height.unpack CommonSquare.slots (packSlots d CommonSquare.slots)
    (by decide +kernel)).intro.intro.proof

private def tested : Rule (conj externalData point) CommonSquare.witnesses := by
  let p := conj externalData point
  have h : Seq [inSquare D,p] p := Seq.top.weak
  have d := ((Seq.mp.liftTree bind).mp h.first).mp (h.second.spec.spec.mp Seq.top)
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def ctx := [Interchange.productsAt,neg (eq 41 I),Distribution.args,conditions]

private def lawAt : Seq ctx Window.localLaws := by
  have h : Seq ctx conditions := Seq.top.weak.weak.weak
  have a : Seq ctx Distribution.args := Seq.top.weak.weak
  have t : Seq ctx Interchange.productsAt := Seq.top
  have m := h.second.second
  have b : Seq ctx (imp (conj (elt 41) (elt 42))
      (all 112 (iff (mul 41 42 112) (acts 41 42 112)))) :=
    (m.first.inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  have l := Seq.pair a.first a.second.first
  have f : Seq ctx (iff (mul 41 42 44) (acts 41 42 44)) := (b.mp l).inst 44 (by decide +kernel)
  have c : Seq ctx (imp (mul 41 42 44) (elt 44)) :=
    (m.second.first.spec.spec.mp l).inst 44 (by decide +kernel)
  have u := c.mp (f.second.mp t.first)
  have r : Seq ctx (imp (elt 42) (wallet 42)) := h.first.inst 42 (by decide +kernel)
  have s : Seq ctx (imp (elt 44) (wallet 44)) := h.first.inst 44 (by decide +kernel)
  exact Seq.pair (h.first.spec.mp a.first) (Seq.pair (r.mp a.second.first) (s.mp u))

def needed : Rule conditions CommonSquare.demand := by
  have h : Seq ctx conditions := Seq.top.weak.weak.weak
  have a : Seq ctx Distribution.args := Seq.top.weak.weak
  have v := h.second.second.second.second
  have p := (v.spec.mp a.first).spec.spec.spec.spec
  have b := (Seq.mp.liftTree allSmall).mp h.second.first
  have u := Seq.pair lawAt (Seq.pair b (Seq.top : Seq ctx Interchange.productsAt))
  have k := (Seq.mp.liftTree tested).mp (Seq.pair u p)
  have f := Seq.gen 46 k.intro (fresh (by decide +kernel))
  have g := Seq.gen 44 (Seq.gen 45 f (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have j := Seq.gen 43 g.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 41 (Seq.gen 42 j (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def connect : Rule (conj ready (conj Stage.total input)) CommonSquare.demand := by
  let p := conj ready (conj Stage.total input)
  have h : Seq [p] p := Seq.top
  have r : Seq [p] layered := h.first.first.first.first.first.first.first
  have t := ((Seq.mp.liftTree Distribution.outputs).mp h.second.first).second
  have a := (Seq.mp.liftTree NestedLevels.allPieces).mp r
  have f := (Seq.mp.liftTree traceLaw).mp h.second.second.first
  have z : Seq [p] conditions := Seq.pair f
    (Seq.pair a (Seq.pair h.first.first.second (Seq.pair t h.second.second.second)))
  exact ((Seq.mp.liftTree needed).mp z).intro.proof

def finish (t : Rule ready Stage.total) (l : Rule ready (all 41 (imp (elt 41) (mul I 41 41))))
    (g : Rule ready input) : Rule ready Distribution.readings :=
  CommonSquare.readings t l (LTF.U1.cut (keep (both t g)) connect)

end LTF.UG2.Geometric
