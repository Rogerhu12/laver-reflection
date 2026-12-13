import LTF.C.FibreGraph

namespace LTF.C.Hilbert.C2.Geometry.TableRow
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

/-! Form a row over an ambient square containing all pairs of
subsets of D. Outputs need not yet be known to belong to the carrier. -/
def link (y z : Nat) := conj (elt y) (acts 110 y z)
def present := all 111 (all 112 (iff (edge 119 111 112) (link 111 112)))
def square := all 111 (all 112 (imp (link 111 112) (query 63 111 112)))
def box := all 42 (all 43 (imp (conj (mem 42 60) (mem 43 60)) (query 63 42 43)))
def basis := conj rankData (conj traces (conj power box))

def ambient : Tree (ex 63 box) := by
  have h : Seq [] (ex 62 (all 42 (all 43 (imp (conj (mem 42 60) (mem 43 60))
      (query 62 42 43))))) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.build)).inst 60 (by decide)
  exact (Alpha.convert h (q := ex 63 box) (by decide)).proof

private def bounds : Rule basis (conj (all 110 (imp (elt 110) (Height.clean 110)))
    (all 110 (imp (Height.clean 110) (mem 110 60)))) := by
  have b : Seq [basis] basis := Seq.top
  have l := Seq.gen 110 (Seq.intro (b.second.first.spec.first.weak.mp Seq.top).first)
    (fresh (by decide +kernel))
  have t := ((Seq.mp.liftTree FibreGraph.traceBound).mp b.first).mp b.second.second.first
  exact (Seq.pair l (Seq.gen 110 t (fresh (by decide +kernel)))).intro.proof

def contain : Rule basis square := by
  let Γ := [link 111 112,basis]
  have b : Seq Γ basis := Seq.top.weak
  have z : Seq Γ (link 111 112) := Seq.top
  have w := (Seq.mp.liftTree bounds).mp b
  have f : Seq Γ (imp (elt 111) (Height.clean 111)) := w.first.inst 111 (by decide)
  have u := w.second
  have a : Seq Γ (imp (Height.clean 111) (mem 111 60)) := u.inst 111 (by decide)
  have c : Seq Γ (imp (Height.clean 112) (mem 112 60)) := u.inst 112 (by decide)
  have d : Seq Γ (imp (conj (mem 111 60) (mem 112 60)) (query 63 111 112)) :=
    (b.second.second.second.inst 111 (by decide)).inst 112 (by decide)
  have k := d.mp (Seq.pair (a.mp (f.mp z.first)) (c.mp z.second.first))
  have v := Seq.gen 112 k.intro (fresh (by decide +kernel))
  exact (Seq.gen 111 v (fresh (by decide +kernel))).intro.proof

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
def definition := all 0 (iff (mem 0 119) (conj (mem 0 63) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 63
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 63 (by decide +kernel)).proof

def separateGraph : Tree (ex 119 definition) :=
  Tree.mp (Alpha.sound 4 raw (ex 119 definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 67 68) (imp (op 16 111 112)
    (conj (eq 67 111) (eq 68 112)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 67 68) (imp (op 16 111 112)
      (conj (eq 67 111) (eq 68 112)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 67 (by decide)).inst 68 (by decide)).inst
      111 (by decide)).inst 112 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 111 112) (link 111 112))) := by
  let Γ := [op 16 111 112,keep 16]
  have o : Seq Γ (op 16 111 112) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (link 111 112) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 67 68::ex 68 (entry 16 67 68)::Γ
    have a : Seq Δ (entry 16 67 68) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (link 111 68) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 111 112) (keep 16)) := by
  let p := entry 16 111 112
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 111 (ex 112 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 111 (Seq.witness 112 a))).intro.proof

private def ctx := [definition,square]
private def test : Seq ctx (iff (mem 16 119) (conj (mem 16 63) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query 119 111 112) (link 111 112)) := by
  apply Seq.intro
  let q := query 119 111 112
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 119) (op 16 111 112)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 111 112) (query 119 111 112)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (link 111 112::ctx) (link 111 112) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 63) (op 16 111 112)
  have b : Seq (p::link 111 112::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

def read : Tree (imp square (imp definition present)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query 119 111 112) (edge 119 111 112)) :=
    (((Seq.mp.liftTree g).inst 119 (by decide)).inst 111 (by decide)).inst 112 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 112 u (fresh (by decide +kernel))
  exact (Seq.gen 111 v (fresh (by decide +kernel))).intro.intro.proof

def subset : Rule definition (RankRule.sub 119 63) := by
  have h : Seq [definition] definition := Seq.top
  have t : Seq [definition] (imp (mem 16 119) (conj (mem 16 63) (keep 16))) :=
    (h.inst 16 (by decide +kernel)).first
  exact (Seq.gen 16 (Seq.intro (t.weak.mp Seq.top).first) (fresh (by decide +kernel))).intro.proof

#print axioms contain
#print axioms read
end LTF.C.Hilbert.C2.Geometry.TableRow
