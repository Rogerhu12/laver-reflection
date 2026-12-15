import LTF.UG1.AbsoluteGrammar

/-! Intersect an arbitrary closed collection with the candidate
language. This supplies a small closed collection for the internal
minimality test. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

def intersection := all 66 (iff (mem 66 63) (conj (mem 66 61) (mem 66 62)))
def sub (f g : Nat) := all 66 (imp (mem 66 f) (mem 66 g))

def meet : Tree (ex 63 intersection) := by
  let p := mem 0 62
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have b : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 61) (mem 0 62))))) := a.inst 61 (by decide +kernel)
  exact (Alpha.convert b (q := ex 63 intersection) (by decide +kernel)).proof

def parts : Rule intersection (conj (sub 63 61) (sub 63 62)) := by
  have k : Seq [intersection] intersection := Seq.top
  have x : Seq [mem 66 63,intersection] (conj (mem 66 61) (mem 66 62)) :=
    k.spec.first.weak.mp Seq.top
  exact (Seq.pair (Seq.gen 66 x.first.intro (fresh (by decide +kernel)))
    (Seq.gen 66 x.second.intro (fresh (by decide +kernel)))).intro.proof

private def hypothesis := conj (grammar 60 61) (conj (grammar 60 62) intersection)

private def closeAtom : Seq [hypothesis] (two 60 60 63 atom) := by
  let p := conj (mem 51 60) (conj (mem 52 60) atom)
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 53 63) (conj (mem 53 61) (mem 53 62))) :=
    h.second.second.inst 53 (by decide +kernel)
  have l := h.first.first.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair v.second.first v.second.second))
  have r := h.second.first.first.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair v.second.first v.second.second))
  have w := Seq.gen 53 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def closeNeg : Seq [hypothesis] (one 63 63 unary) := by
  let p := conj (mem 51 63) unary
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 53 63) (conj (mem 53 61) (mem 53 62))) :=
    h.second.second.inst 53 (by decide +kernel)
  have x : Seq Δ (iff (mem 51 63) (conj (mem 51 61) (mem 51 62))) :=
    h.second.second.inst 51 (by decide +kernel)
  have i := x.first.mp v.first
  have l := h.first.second.first.spec.spec.mp
    (Seq.pair i.first v.second)
  have r := h.second.first.second.first.spec.spec.mp
    (Seq.pair i.second v.second)
  have w := Seq.gen 53 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 51 w (fresh (by decide +kernel))

private def closeImp : Seq [hypothesis] (two 63 63 63 arrow) := by
  let p := conj (mem 51 63) (conj (mem 52 63) arrow)
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 53 63) (conj (mem 53 61) (mem 53 62))) :=
    h.second.second.inst 53 (by decide +kernel)
  have x : Seq Δ (iff (mem 51 63) (conj (mem 51 61) (mem 51 62))) :=
    h.second.second.inst 51 (by decide +kernel)
  have i := x.first.mp v.first
  have y : Seq Δ (iff (mem 52 63) (conj (mem 52 61) (mem 52 62))) :=
    h.second.second.inst 52 (by decide +kernel)
  have j := y.first.mp v.second.first
  have l := h.first.second.second.first.spec.spec.spec.mp
    (Seq.pair i.first (Seq.pair j.first v.second.second))
  have r := h.second.first.second.second.first.spec.spec.spec.mp
    (Seq.pair i.second (Seq.pair j.second v.second.second))
  have w := Seq.gen 53 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def closeAll : Seq [hypothesis] (two 60 63 63 univ) := by
  let p := conj (mem 51 60) (conj (mem 52 63) univ)
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 53 63) (conj (mem 53 61) (mem 53 62))) :=
    h.second.second.inst 53 (by decide +kernel)
  have y : Seq Δ (iff (mem 52 63) (conj (mem 52 61) (mem 52 62))) :=
    h.second.second.inst 52 (by decide +kernel)
  have j := y.first.mp v.second.first
  have l := h.first.second.second.second.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair j.first v.second.second))
  have r := h.second.first.second.second.second.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair j.second v.second.second))
  have w := Seq.gen 53 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

def closedMeet : Rule (conj (grammar 60 61) (conj (grammar 60 62) intersection))
    (grammar 60 63) :=
  (Seq.pair closeAtom (Seq.pair closeNeg (Seq.pair closeImp closeAll))).intro.proof

end LTF.UG1.Absolute.Local
