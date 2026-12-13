import LTF.C.LocalProduct
import LTF.C.Columns
import LTF.C.HeightCover

/-! The raw recurrence only uses multiplication. Build the column before
feeding the recurrence to the orbit theorem, so that its R is exactly
the one used at the descent step. -/
namespace LTF.C.Hilbert.ColumnSetup
open Formula
open Descent (edge R H A I)
open Stage (elt mul g)
open Orbit (Q)
open Height (segments)

def typed := all 0 (all 3 (imp (edge Q 0 3) (elt 3)))
def nextValue := all 0 (all 3 (imp (edge Q 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge Q 5 4) (mul 3 g 4)))))))
def graph := conj Orbit.indices (conj Orbit.bounded (conj Orbit.values
  (conj typed nextValue)))
def algebra := conj (conj (elt I) (elt g))
  (conj Stage.total (conj Stage.units Distribution.readings))
def powers := conj (conj Stage.row Stage.origin)
  (conj (conj (transitive A) graph) Right.powers)
def sources := conj Columns.shared (conj HeightCover.bounded Columns.family)
def setup := conj Statement.inductiveAtZero
  (conj (conj algebra powers) (conj sources Stage.criticalData))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def realized : Tree (imp Stage.covered (imp typed Orbit.realized)) := by
  let Γ := [edge Q 0 3,typed,Stage.covered]
  have t : Seq Γ typed := Seq.top.weak
  have c : Seq Γ Stage.covered := Seq.top.weak.weak
  have h : Seq Γ (imp (elt 3) (ex 0 (conj (mem 0 A) (edge H 3 0)))) :=
    c.inst 3 (by decide)
  have d := h.mp (t.spec.spec.mp Seq.top)
  have u := Seq.gen 3 d.intro (fresh (by decide))
  exact (Seq.gen 0 u (fresh (by decide))).intro.intro.proof

def recurrence : Tree (imp (Stage.column g) (imp typed (imp nextValue Orbit.recurrence))) := by
  let Γ := [succAt 0 5,edge Q 0 3,nextValue,typed,Stage.column g]
  have c : Seq Γ (Stage.column g) := Seq.top.weak.weak.weak.weak
  have t : Seq Γ typed := Seq.top.weak.weak.weak
  have n : Seq Γ nextValue := Seq.top.weak.weak
  have l : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 g 43)))) :=
    c.inst 3 (by decide)
  have y : Seq Γ (iff (edge R 3 4) (mul 3 g 4)) :=
    (l.mp (t.spec.spec.mp Seq.top.weak)).inst 4 (by decide)
  have x := ((n.spec.spec.mp Seq.top.weak).spec.mp Seq.top).spec
  have z := Seq.pair (Seq.intro (y.second.weak.mp (x.first.weak.mp Seq.top)))
    (Seq.intro (x.second.weak.mp (y.first.weak.mp Seq.top)))
  have a := Seq.gen 4 z (fresh (by decide))
  have b := Seq.gen 5 a.intro (fresh (by decide))
  have d := Seq.gen 3 b.intro (fresh (by decide))
  exact (Seq.gen 0 d (fresh (by decide))).intro.intro.intro.proof

def readGraph : Tree (imp Stage.covered (imp (Stage.column g) (imp graph Orbit.graphLaws))) := by
  let Γ := [graph,Stage.column g,Stage.covered]
  have h : Seq Γ graph := Seq.top
  have p := h.second.second.second
  have a := (((Seq.mp.liftTree recurrence).mp Seq.top.weak).mp p.first).mp p.second
  have b := ((Seq.mp.liftTree realized).mp Seq.top.weak.weak).mp p.first
  exact (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair a b)))).intro.intro.intro.proof

def coverage : Tree (imp sources Stage.covered) := by
  have h : Seq [sources] sources := Seq.top
  exact ((((Seq.mp.liftTree HeightCover.cover).mp h.first.second.first).mp
    h.first.first).mp h.second.first).intro.proof

def columns : Tree (imp setup (Stage.allColumns Stage.localData)) := by
  have h : Seq [setup] setup := Seq.top
  have t := h.second.first.first.second.first
  have s := h.second.second.first
  exact ((((Seq.mp.liftTree Columns.build).mp t).mp s.first).mp s.second.second).intro.proof

private def chosen := conj (Stage.column g) Stage.localData
private def assemble : Tree (imp setup (imp chosen LocalProduct.setup)) := by
  let Γ := [chosen,setup]
  have h : Seq Γ setup := Seq.top.weak
  have c : Seq Γ chosen := Seq.top
  have a := h.second.first.first
  have p := h.second.first.second
  have u := (Seq.mp.liftTree coverage).mp h.second.second.first
  have d := (((Seq.mp.liftTree readGraph).mp u).mp c.first).mp p.second.first.second
  have l : Seq Γ Stage.links := Seq.pair c.first p.first
  have o : Seq Γ Stage.leftData := Seq.pair p.second.first.first d
  have m : Seq Γ LocalProduct.graphs := Seq.pair a.first (Seq.pair a.second.first
    (Seq.pair a.second.second.first (Seq.pair a.second.second.second u)))
  have w := Seq.pair m (Seq.pair l (Seq.pair o p.second.second))
  have z := Seq.pair ((Seq.mp.liftTree columns).mp h) h.second.second.second
  exact (Seq.pair h.first (Seq.pair w (Seq.pair c.second z))).intro.intro.proof

private def introduce (p : Formula) : (n : Nat) → Tree (imp p (Stage.bind p n))
  | 0 => (Seq.self (Γ:=[]) p).proof
  | n+1 => by
    have h : Seq [p] (Stage.bind p n) := ⟨introduce p n⟩
    exact (Seq.witness (n+1) h).intro.proof

/-- All cuts and the selected column are hidden only after the raw
recurrence and the generator presentation have been joined. -/
def build : Tree (imp setup LocalProduct.input) := by
  have h : Seq [setup] setup := Seq.top
  have w := ((Seq.mp.liftTree Columns.selectGenerator).mp
    ((Seq.mp.liftTree columns).mp h)).mp h.second.first.first.first.second
  have t : Seq [chosen,setup] LocalProduct.setup :=
    ((Seq.mp.liftTree assemble).mp h.weak).mp Seq.top
  have u : Seq [chosen,setup] LocalProduct.input :=
    (Seq.mp.liftTree (introduce LocalProduct.setup 76)).mp t
  have v := Height.unpack [R,segments] u (by decide +kernel)
  exact (v.intro.mp w).intro.proof

end LTF.C.Hilbert.ColumnSetup
