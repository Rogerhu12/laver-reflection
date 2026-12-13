import LTF.C.CarrierEnds
import LTF.C.IterationDefs

namespace LTF.C.Hilbert.C2.Geometry.Iteration
open Formula
open Stage (g elt mul)

/-- Both orientations use the same generator and the same total table. -/
def tableFacts := conj Stage.total (elt g)

def selectedFacts : Rule selected tableFacts := by
  have h : Seq [selected] selected := Seq.top
  have r := h.first.first
  have z := (Seq.mp.liftTree generator).mp r.first.first
  exact (Seq.pair ((Seq.mp.liftTree total).mp r) z).intro.proof

namespace MakeRow
open Ordered
open EntryCanon (query)
open Descent (edge)
open Right (L)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def link (x y : Nat) := conj (elt x) (mul g x y)
private def square := all 110 (all 111 (imp (link 110 111) (query 62 110 111)))

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
private def definition := all 0 (iff (mem 0 L) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex L definition) :=
  Tree.mp (Alpha.sound 4 raw (ex L definition) (by decide +kernel)) collect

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
private def test : Seq ctx (iff (mem 16 L) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query L 110 111) (link 110 111)) := by
  apply Seq.intro
  let q := query L 110 111
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 L) (op 16 110 111)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 110 111) (query L 110 111)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (link 110 111::ctx) (link 110 111) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 110 111)
  have b : Seq (p::link 110 111::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp square (imp definition fullRow)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query L 110 111) (edge L 110 111)) :=
    (((Seq.mp.liftTree g).inst L (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 111 u (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

private def contain : Rule tableFacts (imp ColumnSpace.square square) := by
  let Γ := [link 110 111,ColumnSpace.square,tableFacts]
  have f : Seq Γ tableFacts := Seq.top.weak.weak
  have s : Seq Γ ColumnSpace.square := Seq.top.weak
  have h : Seq Γ (link 110 111) := Seq.top
  have w := ((Seq.mp.liftTree Distribution.outputs).mp f.first).second
  have a : Seq Γ (imp (conj (elt g) (elt 110))
      (all 49 (imp (mul g 110 49) (elt 49)))) :=
    (w.inst g (by decide)).inst 110 (by decide)
  have t : Seq Γ (imp (mul g 110 111) (elt 111)) :=
    (a.mp (Seq.pair f.second h.first)).inst 111 (by decide)
  have b : Seq Γ (imp (conj (elt 110) (elt 111)) (query 62 110 111)) :=
    (s.inst 110 (by decide)).inst 111 (by decide)
  have d := b.mp (Seq.pair h.first (t.mp h.second))
  have v := Seq.gen 111 d.intro (fresh (by decide))
  exact (Seq.gen 110 v (fresh (by decide))).intro.intro.proof

def build : Rule tableFacts (ex L fullRow) := by
  have d : Seq [tableFacts] (imp ColumnSpace.square square) := ⟨contain⟩
  have u : Seq [tableFacts] (ex L fullRow) := by
    apply Seq.obtainEx (Seq.mp.liftTree ColumnSpace.build) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide)) (by decide)
    have h : Seq [definition,ColumnSpace.square,tableFacts] square := d.weak.weak.mp Seq.top.weak
    exact Seq.witness L (((Seq.mp.liftTree read).mp h).mp Seq.top)
  exact u.intro.proof

end MakeRow

def fullRowAt : Rule selected (ex Right.L fullRow) := by
  have h : Seq [selected] tableFacts := ⟨selectedFacts⟩
  exact ((Seq.mp.liftTree MakeRow.build).mp h).intro.proof

#print axioms fullRowAt
end LTF.C.Hilbert.C2.Geometry.Iteration
