import LTF.C.ExtensionBound

namespace LTF.C.Hilbert.C2.Geometry.ExtensionGraph
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (elt mul)
open CommonRank (acts)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-! Adjoin the point (gamma, eta) to a restriction without
assuming that the given graph already belongs to the ambient rank. -/
open Height (D)
open Extension (envelope topSubsets)
def ranged (j : Nat) := all 110 (all 111 (imp (edge j 110 111) (mem 111 91)))
def link (x y : Nat) := conj (imp (mem x D) (edge 115 x y))
  (imp (neg (mem x D)) (conj (eq x 27) (eq y 90)))
def present := all 110 (all 111 (iff (edge 114 110 111) (link 110 111)))
def square := all 110 (all 111 (imp (link 110 111) (query 62 110 111)))
def fixed := conj Extension.frameData (neg (mem 27 D))
def endpoint (f : Nat) := conj (edge f 27 90) (all 109 (imp (edge f 27 109) (eq 109 90)))
def output (f j : Nat) := conj (mem f 84) (conj (agrees f j) (endpoint f))

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
private def definition := all 0 (iff (mem 0 114) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex 114 definition) :=
  Tree.mp (Alpha.sound 4 raw (ex 114 definition) (by decide +kernel)) collect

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
private def test : Seq ctx (iff (mem 16 114) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query 114 110 111) (link 110 111)) := by
  apply Seq.intro
  let q := query 114 110 111
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 114) (op 16 110 111)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 110 111) (query 114 110 111)) := by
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
  have c : Seq ctx (iff (query 114 110 111) (edge 114 110 111)) :=
    (((Seq.mp.liftTree g).inst 114 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 111 u (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

private def contain : Rule fixed (imp (ranged 115) (imp envelope square)) := by
  let Γ := [link 110 111,envelope,ranged 115,fixed]
  have h : Seq Γ fixed := Seq.top.weak.weak.weak
  have l : Seq Γ (link 110 111) := Seq.top
  have e : Seq Γ envelope := Seq.top.weak
  have r : Seq Γ (ranged 115) := Seq.top.weak.weak
  have b := h.first.second.second
  have v : Seq Γ (imp (mem D 91) (all 41 (imp (mem 41 D) (mem 41 91)))) :=
    b.first.inst D (by decide)
  have k : Seq Γ (imp (mem 110 D) (mem 110 91)) :=
    (v.mp b.second.second.first).inst 110 (by decide)
  have x := e.second.second.first.spec
  have y : Seq Γ (imp (mem 111 91) (mem 111 60)) := e.second.second.first.inst 111 (by decide)
  let p := conj (mem 110 60) (mem 111 60)
  have z : Seq (mem 110 D::Γ) p := Seq.pair (x.weak.mp (k.weak.mp Seq.top))
    (y.weak.mp (r.spec.spec.weak.mp (l.first.weak.mp Seq.top)))
  have n : Seq (neg p::Γ) (neg (mem 110 D)) := Seq.deny (z.intro.weak.weak.mp Seq.top) Seq.top.weak
  have u := l.second.weak.mp n
  have a : Seq (neg p::Γ) (mem 110 60) :=
    ((Seq.ax (.classic (mem 27 60) (mem 110 60))).mp
      ((Seq.ax (.eqChange 110 27 (neg (mem 110 60)) (by decide))).mp u.first)).mp e.second.second.second.first.weak
  have c : Seq (neg p::Γ) (mem 111 60) :=
    ((Seq.ax (.classic (mem 90 60) (mem 111 60))).mp
      ((Seq.ax (.eqChange 111 90 (neg (mem 111 60)) (by decide))).mp u.second)).mp e.second.second.second.second.weak
  have t : Seq Γ (imp p (query 62 110 111)) := (e.second.first.inst 110 (by decide)).inst 111 (by decide)
  have f := t.mp (Seq.raa (Seq.pair a c) Seq.top)
  have m := Seq.gen 111 f.intro (fresh (by decide +kernel))
  exact (Seq.gen 110 m (fresh (by decide +kernel))).intro.intro.intro.proof

private def small : Rule topSubsets (imp (mem 62 84) (imp definition (mem 114 84))) := by
  let Γ := [definition,mem 62 84,topSubsets]
  have h : Seq Γ definition := Seq.top
  have s : Seq Γ topSubsets := Seq.top.weak.weak
  have t : Seq Γ (imp (mem 62 84) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 84)))) := s.inst 62 (by decide)
  have a : Seq Γ (imp (all 34 (imp (mem 34 114) (mem 34 62))) (mem 114 84)) :=
    (t.mp Seq.top.weak).inst 114 (by decide)
  have b := Seq.gen 34 (Seq.intro ((h.inst 34 (by decide)).first.weak.mp Seq.top).first) (fresh (by decide))
  exact (a.mp b).intro.intro.intro.proof

private def onDomain : Rule present (agrees 114 115) := by
  let Γ := [mem 104 D,present]
  have h : Seq Γ present := Seq.top.weak
  have t : Seq Γ (iff (edge 114 104 105) (link 104 105)) := (h.inst 104 (by decide)).inst 105 (by decide)
  have a := Seq.intro ((t.first.weak.mp Seq.top).first.mp (Seq.top.weak : Seq (edge 114 104 105::Γ) (mem 104 D)))
  have v : Seq (edge 115 104 105::Γ) (link 104 105) :=
    Seq.pair (Seq.intro Seq.top.weak) (Seq.intro (Seq.boom Seq.top.weak.weak Seq.top))
  have b := Seq.intro (t.second.weak.mp v)
  have u := Seq.gen 105 (Seq.pair a b) (fresh (by decide))
  exact (Seq.gen 104 u.intro (fresh (by decide))).intro.proof

private def atTop : Rule (neg (mem 27 D)) (imp present (endpoint 114)) := by
  let Γ := [present,neg (mem 27 D)]
  have h : Seq Γ present := Seq.top
  have n : Seq Γ (neg (mem 27 D)) := Seq.top.weak
  have t : Seq Γ (iff (edge 114 27 90) (link 27 90)) := (h.inst 27 (by decide)).inst 90 (by decide)
  have f : Seq Γ (iff (edge 114 27 109) (link 27 109)) := (h.inst 27 (by decide)).inst 109 (by decide)
  have a : Seq Γ (link 27 90) := Seq.pair (Seq.intro (Seq.boom Seq.top n.weak))
    (Seq.intro (Seq.pair (Seq.ax (.refl 27)) (Seq.ax (.refl 90))))
  have k := Seq.gen 109 (Seq.intro ((f.first.weak.mp Seq.top).second.mp n.weak).second) (fresh (by decide))
  exact (Seq.pair (t.second.mp a) k).intro.intro.proof

def build : Rule fixed (imp (ranged 115) (ex 114 (output 114 115))) := by
  let Γ := [ranged 115,fixed]
  have h : Seq Γ fixed := Seq.top.weak
  have a := ((Seq.mp.liftTree contain).mp h).mp (Seq.top : Seq Γ (ranged 115))
  have d : Seq Γ (ex 114 (output 114 115)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Extension.bound).mp h.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := envelope::ex 62 envelope::Γ
    have e : Seq Δ envelope := Seq.top
    have s := a.weak.weak.mp e
    have k := ((Seq.mp.liftTree small).mp h.first.second.first.weak.weak).mp e.first
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide)) (by decide)
    have r := ((Seq.mp.liftTree read).mp s.weak).mp (Seq.top : Seq (definition::Δ) definition)
    have p := (Seq.mp.liftTree onDomain).mp r
    have q := ((Seq.mp.liftTree atTop).mp h.second.weak.weak.weak).mp r
    exact Seq.witness 114 (Seq.pair (k.weak.mp Seq.top) (Seq.pair p q))
  exact d.intro.intro.proof

#print axioms build
end LTF.C.Hilbert.C2.Geometry.ExtensionGraph
