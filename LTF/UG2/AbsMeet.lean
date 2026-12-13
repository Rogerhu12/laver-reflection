import LTF.UG2.AbsGenerated

/-! Adapt the argument of integration/UG1, LTF/UG1/AbsoluteMeet.lean,
to the syntax clauses already proved absolute in this group. -/
namespace LTF.UG2.Absolute.Meet
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.UG2.Relation (fresh)
open CodeLaws (unary)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def single (f : Nat) :=
  all 50 (all 52 (imp (conj (mem 50 f) (unary 50 52)) (mem 52 f)))
def grammar (f : Nat) := conj (clause 6 6 eitherTag (mem 52 f))
  (conj (single f) (conj (clause f f (stamped 3) (mem 52 f))
    (clause 6 f (stamped 4) (mem 52 f))))

def intersection := all 76 (iff (mem 76 9) (conj (mem 76 7) (mem 76 8)))
def sub (f g : Nat) := all 76 (imp (mem 76 f) (mem 76 g))

def meet : Tree (ex 9 intersection) := by
  let p := mem 0 8
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have b : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 7) (mem 0 8))))) := a.inst 7 (by decide)
  exact (Alpha.convert b (q := ex 9 intersection) (by decide)).proof

def parts : Rule intersection (conj (sub 9 7) (sub 9 8)) := by
  have k : Seq [intersection] intersection := Seq.top
  have x : Seq [mem 76 9,intersection] (conj (mem 76 7) (mem 76 8)) :=
    k.spec.first.weak.mp Seq.top
  exact (Seq.pair (Seq.gen 76 x.first.intro (fresh (by decide)))
    (Seq.gen 76 x.second.intro (fresh (by decide)))).intro.proof

private def hypothesis := conj (grammar 7) (conj (grammar 8) intersection)

private def closeAtom : Seq [hypothesis] (clause 6 6 eitherTag (mem 52 9)) := by
  let p := conj (mem 50 6) (conj (mem 51 6) eitherTag)
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) :=
    h.second.second.inst 52 (by decide)
  have l := h.first.first.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair v.second.first v.second.second))
  have r := h.second.first.first.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair v.second.first v.second.second))
  have w := Seq.gen 52 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 50 (Seq.gen 51 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def closeNeg : Seq [hypothesis] (single 9) := by
  let p := conj (mem 50 9) (unary 50 52)
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) :=
    h.second.second.inst 52 (by decide)
  have x : Seq Δ (iff (mem 50 9) (conj (mem 50 7) (mem 50 8))) :=
    h.second.second.inst 50 (by decide)
  have i := x.first.mp v.first
  have l := h.first.second.first.spec.spec.mp
    (Seq.pair i.first v.second)
  have r := h.second.first.second.first.spec.spec.mp
    (Seq.pair i.second v.second)
  have w := Seq.gen 52 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 50 w (fresh (by decide +kernel))

private def closeImp : Seq [hypothesis] (clause 9 9 (stamped 3) (mem 52 9)) := by
  let p := conj (mem 50 9) (conj (mem 51 9) (stamped 3))
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) :=
    h.second.second.inst 52 (by decide)
  have x : Seq Δ (iff (mem 50 9) (conj (mem 50 7) (mem 50 8))) :=
    h.second.second.inst 50 (by decide)
  have i := x.first.mp v.first
  have y : Seq Δ (iff (mem 51 9) (conj (mem 51 7) (mem 51 8))) :=
    h.second.second.inst 51 (by decide)
  have j := y.first.mp v.second.first
  have l := h.first.second.second.first.spec.spec.spec.mp
    (Seq.pair i.first (Seq.pair j.first v.second.second))
  have r := h.second.first.second.second.first.spec.spec.spec.mp
    (Seq.pair i.second (Seq.pair j.second v.second.second))
  have w := Seq.gen 52 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 50 (Seq.gen 51 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def closeAll : Seq [hypothesis] (clause 6 9 (stamped 4) (mem 52 9)) := by
  let p := conj (mem 50 6) (conj (mem 51 9) (stamped 4))
  let Δ := [p,hypothesis]
  have h : Seq Δ hypothesis := Seq.top.weak
  have v : Seq Δ p := Seq.top
  have t : Seq Δ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) :=
    h.second.second.inst 52 (by decide)
  have y : Seq Δ (iff (mem 51 9) (conj (mem 51 7) (mem 51 8))) :=
    h.second.second.inst 51 (by decide)
  have j := y.first.mp v.second.first
  have l := h.first.second.second.second.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair j.first v.second.second))
  have r := h.second.first.second.second.second.spec.spec.spec.mp
    (Seq.pair v.first (Seq.pair j.second v.second.second))
  have w := Seq.gen 52 (t.second.mp (Seq.pair l r)).intro (fresh (by decide +kernel))
  exact Seq.gen 50 (Seq.gen 51 w (fresh (by decide +kernel))) (fresh (by decide +kernel))

def closedMeet : Rule (conj (grammar 7) (conj (grammar 8) intersection))
    (grammar 9) :=
  (Seq.pair closeAtom (Seq.pair closeNeg (Seq.pair closeImp closeAll))).intro.proof

end LTF.UG2.Absolute.Meet
