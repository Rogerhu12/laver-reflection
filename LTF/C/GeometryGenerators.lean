import LTF.C.GuardedGeometry

/-! First separate pairs by the value test of a given representative.
Cut the result on D × D to retain precisely the visible pairs. -/
namespace LTF.C.Hilbert.C2.Geometry.TraceGraph
open Formula Ordered
open Descent (edge R)
open EntryCanon (query)
open Height (D inSquare cell clean describes)

def value (x z : Nat) := ex 18 (conj (edge 115 x 18) (mem z 18))
private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def entry (w x z : Nat) := conj (op w x z) (value x z)
def keep (w : Nat) := ex 37 (ex 38 (entry w 37 38))
def definition := all 0 (iff (mem 0 R) (conj (mem 0 D) (keep 0)))

def separate : Tree (ex R definition) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 D) (keep 0))))) := h.inst D (by decide)
  exact (Alpha.convert z (q := ex R definition) (by decide +kernel)).proof

private def inject : Tree (imp (op 16 37 38) (imp (op 16 42 43)
    (conj (eq 37 42) (eq 38 43)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 38) (imp (op 16 42 43)
      (conj (eq 37 42) (eq 38 43)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      42 (by decide)).inst 43 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 42 43) (value 42 43))) := by
  let Γ := [op 16 42 43,keep 16]
  have o : Seq Γ (op 16 42 43) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have r : Seq Γ (value 42 43) := by
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := entry 16 37 38::ex 38 (entry 16 37 38)::Γ
    have h : Seq Δ (entry 16 37 38) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp h.first).mp o.weak.weak
    have a : Seq Δ (value 42 38) := eqMove e.first h.second (by decide)
    exact eqMove e.second a (by decide)
  exact r.intro.intro.proof

private def retain : Tree (imp (entry 16 42 43) (keep 16)) := by
  have h : Seq [entry 16 42 43] (entry 16 42 43) := Seq.top
  have z : Seq [entry 16 42 43] (ex 38 (entry 16 42 38)) := by
    let n := all 38 (neg (entry 16 42 38))
    have u : Seq [n,entry 16 42 43] n := Seq.top
    exact Seq.deny h.weak (u.inst 43 (by decide))
  let n := all 37 (neg (ex 38 (entry 16 37 38)))
  have u : Seq [n,entry 16 42 43] n := Seq.top
  exact (Seq.deny z.weak (u.inst 42 (by decide))).intro.proof

private def ctx := [conj (mem 42 D) (mem 43 D),definition,LevelQuery.cells D]

private def test : Seq ctx (iff (mem 16 R) (conj (mem 16 D) (keep 16))) := by
  have h : Seq ctx definition := Seq.top.weak
  exact h.inst 16 (by decide)

private def forward : Seq ctx (imp (query R 42 43) (value 42 43)) := by
  apply Seq.intro
  have h : Seq (query R 42 43::ctx) (query R 42 43) := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 R) (op 16 42 43)
  have s : Seq (p::query R 42 43::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp s.first).second).mp s.second

private def reverse : Seq ctx (imp (value 42 43) (query R 42 43)) := by
  have l : Seq ctx (LevelQuery.cells D) := Seq.top.weak.weak
  have t : Seq ctx (imp (conj (mem 42 D) (mem 43 D)) (query D 42 43)) :=
    (l.inst 42 (by decide)).inst 43 (by decide)
  apply Seq.intro
  have m : Seq (value 42 43::ctx) (value 42 43) := Seq.top
  have u := t.weak.mp (Seq.top.weak : Seq (value 42 43::ctx) (conj (mem 42 D) (mem 43 D)))
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 D) (op 16 42 43)
  have a : Seq (p::value 42 43::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair a.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair a.first k)) a.second)

private def read : Rule (LevelQuery.cells D) (imp definition (describes D R 115)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query R 42 43) (edge R 42 43)) := by
    have p : Seq ctx (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
      Seq.mp.liftTree g
    have a := Seq.gen 20 (p.spec.spec.inst 43 (by decide)) (fresh (by decide))
    have b := Seq.gen 21 (a.inst R (by decide)) (fresh (by decide))
    exact b.inst 42 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 43 u.intro (fresh (by decide))
  have w := Seq.gen 42 v (fresh (by decide))
  have j : Seq [definition,LevelQuery.cells D] (imp (inSquare D)
      (iff (cell R) (Height.memberOfValue 115))) :=
    (w.inst 15 (by decide)).inst 16 (by decide)
  exact (Seq.gen 15 (Seq.gen 16 j (fresh (by decide))) (fresh (by decide))).intro.intro.proof

def traceAt (x f : Nat) := conj (clean x) (describes D x f)
private def trim : Rule (describes D R 115) (ex 17 (traceAt 17 115)) := by
  let p := CommonRank.piece R D 17
  let Γ := [p,describes D R 115]
  have c : Seq Γ p := Seq.top
  have r : Seq Γ (describes D R 115) := Seq.top.weak
  have t : Seq Γ (describes D 17 115) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have a : Seq (inSquare D::Γ) (inSquare D) := Seq.top
    have l := c.second.spec.spec.weak.mp a
    have h := r.spec.spec.weak.mp a
    exact Seq.pair (Seq.intro (h.first.weak.mp (l.first.weak.mp Seq.top).second))
      (Seq.intro (l.second.weak.mp (Seq.pair a.weak (h.second.weak.mp Seq.top))))
  let g := Tree.generalize 115 (Tree.generalize 126 RankCutSet.derive)
  have k : Seq [describes D R 115] (ex 17 p) :=
    ((Seq.mp.liftTree g).inst R (by decide)).inst D (by decide)
  have z : Seq [describes D R 115] (ex 17 (traceAt 17 115)) :=
    Seq.obtainEx k (Seq.witness 17 (Seq.pair c.first t)) (fresh (by decide)) (by decide)
  exact z.intro.proof

def build : Rule (LevelQuery.cells D) (ex 17 (traceAt 17 115)) := by
  have h : Seq [LevelQuery.cells D] (LevelQuery.cells D) := Seq.top
  have r := (Seq.mp.liftTree read).mp h
  have u : Seq [LevelQuery.cells D] (ex 17 (traceAt 17 115)) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree trim).mp (r.weak.mp Seq.top)
  exact u.intro.proof

def endpoints : Rule (LevelQuery.cells D) (ex Descent.I (ex Stage.g generators)) := by
  let Γ := [LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top
  let u := Tree.generalize 115 build
  have a : Seq Γ (imp (LevelQuery.cells D) (ex 17 (traceAt 17 92))) :=
    (Seq.mp.liftTree u).inst 92 (by decide)
  have b : Seq Γ (imp (LevelQuery.cells D) (ex 17 (traceAt 17 Right.F))) :=
    (Seq.mp.liftTree u).inst Right.F (by decide)
  have x : Seq Γ (ex Descent.I (traceAt Descent.I 92)) := Alpha.convert (a.mp h) (by decide)
  have y : Seq Γ (ex Stage.g (traceAt Stage.g Right.F)) := Alpha.convert (b.mp h) (by decide)
  have z : Seq Γ (ex Descent.I (ex Stage.g generators)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness Descent.I (Seq.witness Stage.g (Seq.pair Seq.top.weak Seq.top))
  exact z.intro.proof

end LTF.C.Hilbert.C2.Geometry.TraceGraph

namespace LTF.C.Hilbert.C2.Geometry
open Formula

def generatorsAt : Rule IdentityDiagonal.rankData (Height.block [Descent.I,Stage.g] generators) := by
  have h : Seq [IdentityDiagonal.rankData] (LevelQuery.cells Height.D) := ⟨IdentityDiagonal.cells⟩
  exact ((Seq.mp.liftTree TraceGraph.endpoints).mp h).intro.proof

#print axioms generatorsAt
end LTF.C.Hilbert.C2.Geometry
