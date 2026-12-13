import LTF.C.IterationDefs
import LTF.C.MixedSpace

namespace LTF.C.Hilbert.C2.Geometry.Iteration.Least
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (g elt)
open Statement (inductiveAtZero)
set_option maxRecDepth 8192

private theorem freshLeast {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha


/-! Intersection of all relations containing the base and closed
under r. Separate inside omega times the carrier. -/
def closedAt (q : Nat) := conj (baseAt q) (forwardAt q 22)
def forced (i x : Nat) := all 105 (imp (closedAt 105) (edge 105 i x))
def typed (i x : Nat) := conj (inductiveAtZero.change 0 i) (elt x)
def link (i x : Nat) := conj (typed i x) (forced i x)
def present := all 110 (all 111 (iff (edge 55 110 111) (link 110 111)))
def square := all 110 (all 111 (imp (link 110 111) (query 62 110 111)))

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
private def definition := all 0 (iff (mem 0 55) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex 55 definition) :=
  Tree.mp (Alpha.sound 4 raw (ex 55 definition) (by decide +kernel)) collect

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
    apply Seq.obtainEx k _ (freshLeast (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (freshLeast (by decide +kernel)) (by decide +kernel)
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
private def test : Seq ctx (iff (mem 16 55) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query 55 110 111) (link 110 111)) := by
  apply Seq.intro
  let q := query 55 110 111
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (freshLeast (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 55) (op 16 110 111)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 110 111) (query 55 110 111)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (link 110 111::ctx) (link 110 111) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (freshLeast (by decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 110 111)
  have b : Seq (p::link 110 111::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp square (imp definition present)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query 55 110 111) (edge 55 110 111)) :=
    (((Seq.mp.liftTree g).inst 55 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 111 u (freshLeast (by decide +kernel))
  exact (Seq.gen 110 v (freshLeast (by decide +kernel))).intro.intro.proof

def ambient := all 110 (all 112 (imp (conj (mem 110 60) (elt 112)) (query 62 110 112)))
def rectangle : Tree (ex 62 ambient) := by
  have a : Seq [] (ex 62 ambient) :=
    (Seq.mp.liftTree (Tree.generalize Descent.A MixedSpace.mixed)).inst Stage.carrier (by decide)
  exact a.proof

def naturalSet := all 0 (iff (mem 0 60) inductiveAtZero)
def basis := naturalSet
private def contain : Rule basis (imp ambient square) := by
  let Γ := [link 110 111,ambient,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  have a : Seq Γ ambient := Seq.top.weak
  have l : Seq Γ (link 110 111) := Seq.top
  have b : Seq Γ (imp (conj (mem 110 60) (elt 111)) (query 62 110 111)) :=
    a.spec.inst 111 (by decide)
  have t : Seq Γ (iff (mem 110 60) (inductiveAtZero.change 0 110)) := h.inst 110 (by decide)
  have k := b.mp (Seq.pair (t.second.mp l.first.first) l.first.second)
  have v := Seq.gen 111 k.intro (freshLeast (by decide +kernel))
  exact (Seq.gen 110 v (freshLeast (by decide +kernel))).intro.intro.proof

def build : Rule basis (ex 55 present) := by
  have h : Seq [basis] (imp ambient square) := ⟨contain⟩
  have d : Seq [basis] (ex 55 present) := by
    apply Seq.obtainEx (Seq.mp.liftTree rectangle) _ (freshLeast (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (freshLeast (by decide +kernel)) (by decide +kernel)
    have v : Seq [definition,ambient,basis] square := h.weak.weak.mp Seq.top.weak
    exact Seq.witness 55 (((Seq.mp.liftTree read).mp v).mp Seq.top)
  exact d.intro.proof

#print axioms build
end LTF.C.Hilbert.C2.Geometry.Iteration.Least
