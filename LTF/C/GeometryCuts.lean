import LTF.C.CutRows

/-! Bound both the old trace and its canonical row in the same power set. -/
namespace LTF.C.Hilbert.C2.Geometry.CutSet
open Formula Ordered
open Height (D clean pairAt tests cell inSquare)
open Stage (elt)
open IdentityDiagonal (rankData)
open Descent (edge)
open Diagonal (cuts)
open CutRows (rowAt)
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def link (x y : Nat) := conj (elt x) (rowAt x y)
def present := all 110 (all 111 (iff (edge cuts 110 111) (link 110 111)))
def square := all 110 (all 111 (imp (link 110 111) (query 62 110 111)))

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
private def definition := all 0 (iff (mem 0 cuts) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex cuts definition) :=
  Tree.mp (Alpha.sound 4 raw (ex cuts definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 67 68) (imp (op 16 110 111)
    (conj (eq 67 110) (eq 68 111)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 67 68) (imp (op 16 110 111)
      (conj (eq 67 110) (eq 68 111)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 67 (by decide)).inst 68 (by decide)).inst
      110 (by decide)).inst 111 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 110 111) (link 110 111))) := by
  let Γ := [op 16 110 111,keep 16]
  have o : Seq Γ (op 16 110 111) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (link 110 111) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 67 68::ex 68 (entry 16 67 68)::Γ
    have a : Seq Δ (entry 16 67 68) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (link 110 68) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 110 111) (keep 16)) := by
  let p := entry 16 110 111
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 110 (ex 111 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 110 (Seq.witness 111 a))).intro.proof

private def ctx := [definition,square]
private def test : Seq ctx (iff (mem 16 cuts) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query cuts 110 111) (link 110 111)) := by
  apply Seq.intro
  let q := query cuts 110 111
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 cuts) (op 16 110 111)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 110 111) (query cuts 110 111)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (link 110 111::ctx) (link 110 111) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 110 111)
  have b : Seq (p::link 110 111::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp square (imp definition present)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query cuts 110 111) (edge cuts 110 111)) :=
    (((Seq.mp.liftTree g).inst cuts (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 111 u (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

private def part (x : Nat) := all 13 (imp (mem 13 x) (mem 13 D))
private def power := all 55 (iff (mem 55 60) (part 55))
private def ambient := all 42 (all 43 (imp (conj (mem 42 60) (mem 43 60)) (query 62 42 43)))
private def baseData := conj rankData traces

private def subTrace : Rule (tests D (cell D)) (imp (clean 110) (part 110)) := by
  let Γ := [mem 13 110,clean 110,tests D (cell D)]
  have a : Seq Γ (tests D (cell D)) := Seq.top.weak.weak
  have k : Seq Γ (clean 110) := Seq.top.weak
  let p := conj (inSquare D) (pairAt 13)
  have t : Seq Γ (imp (mem 13 110) (ex 15 (ex 16 p))) := k.inst 13 (by decide)
  have d : Seq Γ (mem 13 D) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := p::ex 16 p::Γ
    have u : Seq Δ p := Seq.top
    apply Seq.obtainEx (a.spec.spec.weak.weak.mp u.first) _ (fresh (by decide)) (by decide)
    let m := conj (mem 7 D) (pairAt 7)
    have w : Seq (m::Δ) m := Seq.top
    have e := ((Seq.mp.liftTree PairExt.unique).mp w.second).mp u.second.weak
    exact eqMove e w.first (by decide)
  exact (Seq.gen 13 d.intro (fresh (by decide))).intro.intro.proof

private def contain : Rule baseData (imp power (imp ambient square)) := by
  let Γ := [link 110 111,ambient,power,baseData]
  have t : Seq Γ baseData := Seq.top.weak.weak.weak
  have p : Seq Γ power := Seq.top.weak.weak
  have a : Seq Γ ambient := Seq.top.weak
  have z : Seq Γ (link 110 111) := Seq.top
  have k := (Seq.mp.liftTree SegmentQuery.asCells).mp ((Seq.mp.liftTree IdentityDiagonal.cells).mp t.first)
  have x := ((Seq.mp.liftTree subTrace).mp k).mp (t.second.spec.first.mp z.first).first
  have y := (Seq.mp.liftTree CutRows.subsetD).mp z.second
  have m : Seq Γ (iff (mem 110 60) (part 110)) := p.inst 110 (by decide)
  have n : Seq Γ (iff (mem 111 60) (part 111)) := p.inst 111 (by decide)
  have s : Seq Γ (imp (conj (mem 110 60) (mem 111 60)) (query 62 110 111)) :=
    (a.inst 110 (by decide)).inst 111 (by decide)
  have d := s.mp (Seq.pair (m.second.mp x) (n.second.mp y))
  have v := Seq.gen 111 d.intro (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.intro.proof

private def space : Rule baseData (ex 62 square) := by
  have b : Seq [] (ex 60 power) := Alpha.convert ((Seq.ax .power).inst D (by decide)) (by decide)
  have a : Seq [] (ex 62 ambient) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.build)).inst 60 (by decide)
  have d : Seq [baseData] (imp power (imp ambient square)) := ⟨contain⟩
  have w : Seq [baseData] (ex 62 square) := by
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 62 ((d.weak.weak.mp Seq.top.weak).mp Seq.top)
  exact w.intro.proof

private def allRows : Rule present rows := by
  let Γ := [elt 110,present]
  have a : Seq Γ present := Seq.top.weak
  have k : Seq Γ (iff (edge cuts 110 112) (link 110 112)) := a.spec.inst 112 (by decide +kernel)
  let f := all 112 (imp (edge cuts 110 112) (eq 111 112))
  have d : Seq Γ (ex 111 (conj (edge cuts 110 111) f)) := by
    apply Seq.obtainEx (Seq.mp.liftTree CutRows.separateGraph) _ (fresh (by decide +kernel)) (by decide)
    let Δ := rowAt 110 111::Γ
    have z : Seq Δ (rowAt 110 111) := Seq.top
    have e := a.spec.spec.second.weak.mp (Seq.pair (Seq.top.weak : Seq Δ (elt 110)) z)
    have u := (Seq.mp.liftTree CutRows.unique).mp z
    have r : Seq Δ f := Seq.gen 112 (Seq.intro (u.weak.mp (k.first.weak.weak.mp Seq.top).second))
      (fresh (by decide +kernel))
    exact Seq.witness 111 (Seq.pair e r)
  exact (Seq.gen 110 d.intro (fresh (by decide +kernel))).intro.proof

private def properties : Rule baseData (imp present (conj rows cutsLaw)) := by
  let Γ := [edge cuts 110 111,present,baseData]
  have h : Seq Γ baseData := Seq.top.weak.weak
  have a : Seq Γ present := Seq.top.weak
  have z := a.spec.spec.first.mp Seq.top
  have v := ((Seq.mp.liftTree CutRows.read).mp h.first).mp z.second
  have t := Seq.gen 111 (Seq.pair z.first v).intro (fresh (by decide +kernel))
  have l := Seq.gen 110 t (fresh (by decide +kernel))
  have b : Seq [present,baseData] rows := (Seq.mp.liftTree allRows).mp Seq.top
  exact (Seq.pair b l).intro.intro.proof

def build : Rule (conj rankData traces) (ex cuts (conj rows cutsLaw)) := by
  have z : Seq [baseData] (ex 62 square) := ⟨space⟩
  have p : Seq [baseData] (imp present (conj rows cutsLaw)) := ⟨properties⟩
  have d : Seq [baseData] (ex cuts (conj rows cutsLaw)) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq [definition,square,baseData] present :=
      ((Seq.mp.liftTree read).mp Seq.top.weak).mp Seq.top
    exact Seq.witness cuts (p.weak.weak.mp t)
  exact d.intro.proof

end LTF.C.Hilbert.C2.Geometry.CutSet

namespace LTF.C.Hilbert.C2.Geometry
open Formula
set_option maxRecDepth 8192

def cutRows : Rule powers (ex Diagonal.cuts system) := by
  have p : Seq [powers] powers := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp p.first
  have a := (Seq.mp.liftTree rank).mp c
  have h := (Seq.mp.liftTree CutSet.build).mp (Seq.pair a c.second.first)
  have t : Seq [powers] (ex Diagonal.cuts system) := by
    apply Seq.obtainEx h _ (by intro x hx; obtain rfl := List.mem_singleton.mp hx; decide +kernel) (by decide +kernel)
    exact Seq.witness Diagonal.cuts (Seq.pair p.weak Seq.top)
  exact t.intro.proof

#check cutRows
#print axioms cutRows
end LTF.C.Hilbert.C2.Geometry
