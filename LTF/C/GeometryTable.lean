import LTF.C.TableRow

namespace LTF.C.Hilbert.C2.Geometry.TableGraph
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (elt mul)
open CommonRank (acts)
open IdentityDiagonal (rankData)
open CutSet (power)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-! Collect rows in a rectangle bounded by the carrier and a power
set of the ambient square. Decode the curried table at arbitrary z. -/
def rowAt (x r : Nat) := all 0 (iff (mem 0 r) (conj (mem 0 63)
  (ex 67 (ex 68 (conj (op 0 67 68) (conj (elt 67) (acts x 67 68)))))))
def link (x r : Nat) := conj (elt x) (rowAt x r)
def present := all 110 (all 119 (iff (edge Stage.table 110 119) (link 110 119)))
def square := all 110 (all 119 (imp (link 110 119) (query 62 110 119)))

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 70 (ex 71 (entry w 70 71))
private def definition := all 0 (iff (mem 0 Stage.table) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex Stage.table definition) :=
  Tree.mp (Alpha.sound 4 raw (ex Stage.table definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 70 71) (imp (op 16 110 119)
    (conj (eq 70 110) (eq 71 119)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 70 71) (imp (op 16 110 119)
      (conj (eq 70 110) (eq 71 119)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 70 (by decide)).inst 71 (by decide)).inst
      110 (by decide)).inst 119 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 110 119) (link 110 119))) := by
  let Γ := [op 16 110 119,keep 16]
  have o : Seq Γ (op 16 110 119) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (link 110 119) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 70 71::ex 71 (entry 16 70 71)::Γ
    have a : Seq Δ (entry 16 70 71) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (link 110 71) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 110 119) (keep 16)) := by
  let p := entry 16 110 119
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 110 (ex 119 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 110 (Seq.witness 119 a))).intro.proof

private def ctx := [definition,square]
private def test : Seq ctx (iff (mem 16 Stage.table) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query Stage.table 110 119) (link 110 119)) := by
  apply Seq.intro
  let q := query Stage.table 110 119
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 Stage.table) (op 16 110 119)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 110 119) (query Stage.table 110 119)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (link 110 119::ctx) (link 110 119) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 110 119)
  have b : Seq (p::link 110 119::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp square (imp definition present)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query Stage.table 110 119) (edge Stage.table 110 119)) :=
    (((Seq.mp.liftTree g).inst Stage.table (by decide)).inst 110 (by decide)).inst 119 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 119 u (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

private def ambient := all 110 (all 112
  (imp (conj (elt 110) (mem 112 64)) (query 62 110 112)))

private def rectangle : Tree (ex 62 ambient) := by
  let f := Tree.generalize 60 (Tree.generalize Descent.A MixedSpace.mixed)
  have k : Seq [] (ex 62 ambient) :=
    ((Seq.mp.liftTree f).inst Stage.carrier (by decide)).inst 64 (by decide)
  exact k.proof

private def rowPower := all 55 (iff (mem 55 64) (RankRule.sub 55 63))

private def contain : Rule rowPower (imp ambient square) := by
  let Γ := [link 110 119,ambient,rowPower]
  have h : Seq Γ (link 110 119) := Seq.top
  have p : Seq Γ rowPower := Seq.top.weak.weak
  have a : Seq Γ ambient := Seq.top.weak
  have m : Seq Γ (iff (mem 119 64) (RankRule.sub 119 63)) := p.inst 119 (by decide)
  have d : Seq Γ (imp (conj (elt 110) (mem 119 64)) (query 62 110 119)) :=
    a.spec.inst 119 (by decide)
  have k := m.second.mp ((Seq.mp.liftTree TableRow.subset).mp h.second)
  have v := Seq.gen 119 (d.mp (Seq.pair h.first k)).intro (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

private def make : Tree (ex Stage.table present) := by
  have p : Seq [] (ex 64 rowPower) :=
    Alpha.convert ((Seq.ax .power).inst 63 (by decide)) (by decide)
  have d : Seq [] (ex Stage.table present) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree rectangle) _ (fresh (by decide)) (by decide +kernel)
    have k : Seq [ambient,rowPower] square :=
      ((Seq.mp.liftTree contain).mp Seq.top.weak).mp Seq.top
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide)) (by decide +kernel)
    exact Seq.witness Stage.table (((Seq.mp.liftTree read).mp k.weak).mp Seq.top)
  exact d.proof

private def atRow := conj (edge Stage.table 110 119) (edge 119 111 112)
private def cellCtx := [conj (elt 110) (elt 111),present,TableRow.basis]

private def cell : Seq cellCtx (iff (mul 110 111 112) (acts 110 111 112)) := by
  have b : Seq cellCtx TableRow.basis := Seq.top.weak.weak
  have p : Seq cellCtx present := Seq.top.weak
  have h : Seq cellCtx (conj (elt 110) (elt 111)) := Seq.top
  have u := (Seq.mp.liftTree TableRow.read).mp ((Seq.mp.liftTree TableRow.contain).mp b)
  have a : Seq (ex 119 atRow::cellCtx) (acts 110 111 112) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := atRow::ex 119 atRow::cellCtx
    have f : Seq Γ atRow := Seq.top
    have c := (p.spec.spec.first.weak.weak.mp f.first).second
    exact ((u.weak.weak.mp c).spec.spec.first.mp f.second).second
  have d : Seq (acts 110 111 112::cellCtx) (ex 119 atRow) := by
    apply Seq.obtainEx (Seq.mp.liftTree TableRow.separateGraph) _ (fresh (by decide +kernel)) (by decide +kernel)
    have z : Seq (TableRow.definition::acts 110 111 112::cellCtx) TableRow.definition := Seq.top
    have e := p.spec.spec.second.weak.weak.mp (Seq.pair h.first.weak.weak z)
    have r := (u.weak.weak.mp z).spec.spec.second.mp (Seq.pair h.second.weak.weak Seq.top.weak)
    exact Seq.witness 119 (Seq.pair e r)
  let f := iff (ex 119 atRow) (acts 110 111 112)
  let q := iff (mul 110 111 112) (acts 110 111 112)
  exact (Seq.mp.liftTree (Alpha.sound 10 f q (by decide +kernel))).mp (Seq.pair a.intro d.intro)

private def decode : Rule TableRow.basis (imp present CommonRank.law) := by
  have w := Seq.gen 112 cell (fresh (by decide +kernel))
  have v := Seq.gen 111 w.intro (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

def build : Rule (conj rankData traces) (ex Stage.table CommonRank.law) := by
  let s := conj rankData traces
  have p : Seq [s] (ex 60 power) := Alpha.convert ((Seq.ax .power).inst Height.D (by decide)) (by decide)
  have d : Seq [s] (ex Stage.table CommonRank.law) := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree TableRow.ambient) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [TableRow.box,power,s]
    have h : Seq Γ s := Seq.top.weak.weak
    have a : Seq Γ TableRow.basis := Seq.pair h.first (Seq.pair h.second (Seq.pair Seq.top.weak Seq.top))
    apply Seq.obtainEx (Seq.mp.liftTree make) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness Stage.table (((Seq.mp.liftTree decode).mp a.weak).mp Seq.top)
  exact d.intro.proof

end LTF.C.Hilbert.C2.Geometry.TableGraph

namespace LTF.C.Hilbert.C2.Geometry
open Formula
set_option maxRecDepth 8192

def table : Rule carrierData (ex Stage.table products) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have k := (Seq.mp.liftTree TableGraph.build).mp (Seq.pair ((Seq.mp.liftTree rank).mp h) h.second.first)
  have d : Seq [carrierData] (ex Stage.table products) := by
    apply Seq.obtainEx k _ (by intro x hx; obtain rfl := List.mem_singleton.mp hx; decide +kernel) (by decide +kernel)
    exact Seq.witness Stage.table (Seq.pair h.weak Seq.top)
  exact d.intro.proof

#check table
#print axioms table
end LTF.C.Hilbert.C2.Geometry
