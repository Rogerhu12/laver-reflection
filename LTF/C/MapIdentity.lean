import LTF.C.MapRestriction

/-! Separate the identity graph inside D and prove that its only
entries are diagonal. Pair closure supplies a value at every argument. -/
namespace LTF.C.Hilbert.C2.Geometry.MapIdentity
open LTF Formula Ordered
open EntryCanon (query)
open Height (D)
open Descent (edge)
open MapRestriction (graph)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def diag (w i : Nat) := conj (mem i D) (op w i i)
private def keep (w : Nat) := ex 37 (diag w 37)
private def spec := all 0 (iff (mem 0 92) (conj (mem 0 D) (keep 0)))

private def separate : Tree (ex 92 spec) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 D) (keep 0))))) := h.inst D (by decide)
  exact (Alpha.convert z (q := ex 92 spec) (by decide)).proof

private def pairs := all 36 (imp (mem 36 92)
  (ex 37 (ex 38 (conj (mem 37 D) (op 36 37 38)))))
private def clean : Rule spec pairs := by
  let Γ := [mem 36 92,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ (iff (mem 36 92) (conj (mem 36 D) (keep 36))) := h.inst 36 (by decide)
  let p := conj (mem 37 D) (op 36 37 38)
  have u : Seq Γ (ex 37 (ex 38 p)) := by
    apply Seq.obtainEx (t.first.mp Seq.top).second _ (fresh (by decide)) (by decide)
    apply Seq.witness 37
    let n := all 38 (neg p)
    have a : Seq (n::diag 36 37::Γ) n := Seq.top
    have b : Seq (diag 36 37::Γ) (diag 36 37) := Seq.top
    exact Seq.deny b.weak (a.inst 37 (by decide))
  exact (Seq.gen 36 u.intro (fresh (by decide))).intro.proof

private def fixed := all 36 (imp (mem 36 D) (query 92 36 36))
private def hits : Tree (imp (LevelQuery.cells D) (imp spec fixed)) := by
  let Γ := [mem 36 D,spec,LevelQuery.cells D]
  have x : Seq Γ (mem 36 D) := Seq.top
  have h : Seq Γ spec := Seq.top.weak
  have k : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak
  have t : Seq Γ (iff (mem 16 92) (conj (mem 16 D) (keep 16))) := h.inst 16 (by decide)
  have a : Seq Γ (imp (conj (mem 36 D) (mem 36 D)) (query D 36 36)) :=
    (k.inst 36 (by decide)).inst 36 (by decide)
  have z : Seq Γ (query 92 36 36) := by
    apply Seq.obtainEx (a.mp (Seq.pair x x)) _ (fresh (by decide)) (by decide)
    let p := conj (mem 16 D) (op 16 36 36)
    have w : Seq (p::Γ) p := Seq.top
    have u : Seq (p::Γ) (keep 16) := by
      let n := all 37 (neg (diag 16 37))
      have r : Seq (n::p::Γ) n := Seq.top
      exact Seq.deny (Seq.pair x.weak w.second).weak (r.inst 36 (by decide))
    exact Seq.witness 16 (Seq.pair (t.second.weak.mp (Seq.pair w.first u)) w.second)
  exact (Seq.gen 36 z.intro (fresh (by decide))).intro.intro.proof

private def inject : Tree (imp (op 16 37 37) (imp (op 16 36 38)
    (conj (eq 37 36) (eq 37 38)))) := by
  let g := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 37) (imp (op 16 36 38)
      (conj (eq 37 36) (eq 37 38)))) :=
    (((((Seq.mp.liftTree g).inst 16 (by decide)).inst 37 (by decide)).inst 37 (by decide)).inst
      36 (by decide)).inst 38 (by decide)
  exact h.proof

private def unique : Rule spec (imp (query 92 36 38) (eq 36 38)) := by
  let Γ := [query 92 36 38,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ (iff (mem 16 92) (conj (mem 16 D) (keep 16))) := h.inst 16 (by decide)
  have z : Seq Γ (eq 36 38) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (mem 16 92) (op 16 36 38)
    have w : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (t.first.weak.mp w.first).second _ (fresh (by decide)) (by decide)
    have a : Seq (diag 16 37::p::Γ) (diag 16 37) := Seq.top
    have b := ((Seq.mp.liftTree inject).mp a.second).mp w.second.weak
    exact eqMove b.first b.second rfl
  exact z.intro.intro.proof

private def complete : Tree (imp spec (imp fixed (Coordinate.total 92 D))) := by
  let Γ := [mem 36 D,fixed,spec]
  have d : Seq Γ fixed := Seq.top.weak
  have s : Seq Γ spec := Seq.top.weak.weak
  let p := conj (query 92 36 37) (all 38 (imp (query 92 36 38) (eq 37 38)))
  have k := Seq.gen 38 ((Seq.mp.liftTree unique).mp s) (fresh (by decide))
  have e : Seq Γ (ex 37 p) := by
    let n := all 37 (neg p)
    have a : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (d.spec.mp Seq.top) k).weak (a.inst 36 (by decide))
  exact (Seq.gen 36 e.intro (fresh (by decide))).intro.intro.proof

private def diagonal : Rule fixed (all 94 (imp (mem 94 D) (edge 92 94 94))) := by
  let Γ := [mem 94 D,fixed]
  have f : Seq Γ fixed := Seq.top.weak
  have v : Seq Γ (imp (mem 94 D) (query 92 94 94)) := f.inst 94 (by decide)
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have u : Seq Γ (iff (query 92 94 94) (edge 92 94 94)) :=
    (((Seq.mp.liftTree g).inst 92 (by decide)).inst 94 (by decide)).inst 94 (by decide)
  exact (Seq.gen 94 (u.first.mp (v.mp Seq.top)).intro (fresh (by decide))).intro.proof

def build : Rule (LevelQuery.cells D) (ex 92 identity) := by
  let Γ := [spec,LevelQuery.cells D]
  have s : Seq Γ spec := Seq.top
  have h := ((Seq.mp.liftTree hits).mp Seq.top.weak).mp s
  have g : Seq Γ (graph 92 D) := Seq.pair ((Seq.mp.liftTree clean).mp s)
    (((Seq.mp.liftTree complete).mp s).mp h)
  let f := OpenB.read (B.EmbeddingFormula.functionOn (92 : Fin 100) 30)
  have v := (Seq.mp.liftTree (Alpha.sound 64 (graph 92 D) f (by decide +kernel))).mp g
  have a : Seq Γ identity := Seq.pair v ((Seq.mp.liftTree diagonal).mp h)
  have w : Seq [LevelQuery.cells D] (ex 92 identity) :=
    Seq.obtainEx (Seq.mp.liftTree separate) (Seq.witness 92 a) (fresh (by decide)) (by decide)
  exact w.intro.proof

end LTF.C.Hilbert.C2.Geometry.MapIdentity

namespace LTF.C.Hilbert.C2.Geometry
open Formula
set_option maxRecDepth 8192

private theorem mapFresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- Both maps are constructed on the same level of the given seed. -/
def maps : Rule layered (Height.block [92,53] restricted) := by
  have h : Seq [layered] layered := Seq.top
  have r : Seq [layered] IdentityDiagonal.rankData :=
    Seq.pair h.second.first.first h.second.second.first
  have i := (Seq.mp.liftTree MapIdentity.build).mp ((Seq.mp.liftTree IdentityDiagonal.cells).mp r)
  have f := (Seq.mp.liftTree MapRestriction.build).mp h
  have a : Seq [layered] (ex 92 (ex 53 restricted)) := by
    apply Seq.obtainEx i _ (mapFresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx f.weak _ (mapFresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 92 (Seq.witness 53 (Seq.pair h.weak.weak (Seq.pair Seq.top.weak Seq.top)))
  exact a.intro.proof

#check maps
#print axioms maps
end LTF.C.Hilbert.C2.Geometry
