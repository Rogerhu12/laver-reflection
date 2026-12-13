import LTF.C.ColumnSpace
import LTF.C.ColumnProof
import LTF.C.Distribution

/-! Construct an actual set of edges for a fixed right factor. In the
reverse inclusion the candidate output is initially arbitrary. It is
typed using unrestricted uniqueness in Stage.total before the pair is
placed in the carrier square. -/
namespace LTF.C.Hilbert.ColumnSet
open Formula Ordered
open Descent (edge R)
open EntryCanon (query)
open Stage (elt mul total column)
open ColumnSpace (square)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def entry (w x z : Nat) := conj (op w x z) (mul x 115 z)
def keep (w : Nat) := ex 37 (ex 38 (entry w 37 38))
def definition := all 0 (iff (mem 0 R) (conj (mem 0 62) (keep 0)))

def separate : Tree (ex R definition) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 62) (keep 0))))) := h.inst 62 (by decide)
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

private def recover : Tree (imp (keep 16) (imp (op 16 42 43) (mul 42 115 43))) := by
  let Γ := [op 16 42 43,keep 16]
  have o : Seq Γ (op 16 42 43) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have r : Seq Γ (mul 42 115 43) := by
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := entry 16 37 38::ex 38 (entry 16 37 38)::Γ
    have h : Seq Δ (entry 16 37 38) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp h.first).mp o.weak.weak
    have a : Seq Δ (mul 42 115 38) := eqMove e.first h.second (by decide)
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

private def typed : Tree (imp total (imp (conj (elt 42) (elt 115))
    (imp (mul 42 115 43) (elt 43)))) := by
  have h : Seq [total] total := Seq.top
  have t := ((Seq.mp.liftTree Distribution.outputs).mp h).second
  have d := Seq.gen 41 (t.spec.inst 115 (by decide)) (fresh (by decide))
  have u : Seq [total] (imp (conj (elt 42) (elt 115))
      (all 49 (imp (mul 42 115 49) (elt 49)))) := d.inst 42 (by decide)
  have a : Seq [conj (elt 42) (elt 115),total] (imp (mul 42 115 43) (elt 43)) :=
    (u.weak.mp Seq.top).inst 43 (by decide)
  exact a.intro.intro.proof

private def ctx := [elt 42,definition,square,elt 115,total]

private def test : Seq ctx (iff (mem 16 R) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top.weak
  exact h.inst 16 (by decide)

private def forward : Seq ctx (imp (query R 42 43) (mul 42 115 43)) := by
  apply Seq.intro
  have h : Seq (query R 42 43::ctx) (query R 42 43) := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 R) (op 16 42 43)
  have s : Seq (p::query R 42 43::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp s.first).second).mp s.second

private def reverse : Seq ctx (imp (mul 42 115 43) (query R 42 43)) := by
  have t : Seq ctx total := Seq.top.weak.weak.weak.weak
  have y : Seq ctx (elt 115) := Seq.top.weak.weak.weak
  have x : Seq ctx (elt 42) := Seq.top
  have s : Seq ctx square := Seq.top.weak.weak
  have f := ((Seq.mp.liftTree typed).mp t).mp (Seq.pair x y)
  apply Seq.intro
  have m : Seq (mul 42 115 43::ctx) (mul 42 115 43) := Seq.top
  have u := s.spec.spec.weak.mp (Seq.pair x.weak (f.weak.mp m))
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 62) (op 16 42 43)
  have a : Seq (p::mul 42 115 43::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair a.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair a.first k)) a.second)

def read : Tree (imp total (imp (elt 115) (imp square (imp definition (column 115))))) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query R 42 43) (edge R 42 43)) := by
    have p : Seq ctx (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
      Seq.mp.liftTree g
    have a := Seq.gen 20 (p.spec.spec.inst 43 (by decide)) (fresh (by decide))
    have b := Seq.gen 21 (a.inst R (by decide)) (fresh (by decide))
    exact b.inst 42 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 43 u (fresh (by decide))
  exact (Seq.gen 42 v.intro (fresh (by decide))).intro.intro.intro.intro.proof

def build : Tree (imp total (imp (elt 115) (ex R (column 115)))) := by
  let Γ := [elt 115,total]
  have t : Seq Γ total := Seq.top.weak
  have d := ((Seq.mp.liftTree read).mp t).mp Seq.top
  have r : Seq Γ (ex R (column 115)) := by
    apply Seq.obtainEx (Seq.mp.liftTree ColumnSpace.build) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    exact Seq.witness R ((d.weak.weak.mp Seq.top.weak).mp Seq.top)
  exact r.intro.intro.proof

end LTF.C.Hilbert.ColumnSet
