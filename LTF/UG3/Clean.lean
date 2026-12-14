import LTF.UG3.Query
import LTF.UG3.Basic

namespace LTF.UG3
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (F T D clean tests cell describes inSquare lookup)
open Stage (elt mul)
open Descent (edge R)
set_option maxRecDepth 8192

namespace Recognition
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def old := conj (clean 3) (Guard.old 3)
private def represented : Rule traces (imp old (elt 3)) := by
  let Γ := [old,traces]
  let p := fun f => conj (mem f Height.pool) (describes D 3 f)
  have h : Seq Γ traces := Seq.top.weak
  have s : Seq Γ old := Seq.top
  have a : Seq Γ (iff (elt 3) (conj (clean 3) (ex 111 (p 111)))) := h.inst 3 (by decide)
  have w : Seq Γ (ex 111 (p 111)) := by
    apply Seq.deny s.second.weak
    exact (Seq.top (p := all 111 (neg (p 111)))).inst F (by decide)
  exact (a.second.mp (Seq.pair s.first w)).intro.intro.proof

private def decode : Rule Square.queryLaw (imp Guard.result (acts 3 115 T)) := by
  let Γ := [Guard.result,Square.queryLaw]
  have h : Seq Γ Square.queryLaw := Seq.top.weak
  have d : Seq Γ Guard.result := Seq.top
  have a : Seq Γ (tests D (iff (cell T) (query 3 115))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have r : Seq (inSquare D::Γ) (iff (query 3 115) lookup) := h.spec.spec.weak.mp Seq.top
    have m : Seq (inSquare D::Γ) (iff (cell T) lookup) := d.second.spec.spec.weak.mp Seq.top
    exact Seq.pair (Seq.intro (r.second.weak.mp (m.first.weak.mp Seq.top)))
      (Seq.intro (m.second.weak.mp (r.first.weak.mp Seq.top)))
  exact (Seq.pair d.first a).intro.intro.proof

private def column := conj (elt 115) (conj (Stage.column 115) (coords 115))
private def context := conj traces (conj law (conj column
  (imp (describes D 3 F) Square.queryLaw)))

private def useColumn : Rule context (imp old (imp Guard.result (edge R 3 T))) := by
  let Γ := [Guard.result,old,context]
  have h : Seq Γ context := Seq.top.weak.weak
  have t : Seq Γ old := Seq.top.weak
  have x := ((Seq.mp.liftTree represented).mp h.first).mp t
  have k := h.second.second
  have a := ((Seq.mp.liftTree decode).mp (k.second.mp t.second.second)).mp
    (Seq.top : Seq Γ Guard.result)
  have e : Seq Γ (imp (conj (elt 3) (elt 115)) (all 112
      (iff (mul 3 115 112) (acts 3 115 112)))) :=
    (h.second.first.inst 3 (by decide)).inst 115 (by decide)
  have m : Seq Γ (iff (mul 3 115 T) (acts 3 115 T)) :=
    (e.mp (Seq.pair x k.first.first)).inst T (by decide)
  have r : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 115 43)))) :=
    k.first.second.first.inst 3 (by decide)
  have z : Seq Γ (iff (edge R 3 T) (mul 3 115 T)) := (r.mp x).inst T (by decide)
  exact (z.second.mp (m.second.mp a)).intro.intro.intro.proof

def allOld : Rule (conj ready column) Guard.guarded := by
  let p := conj ready column
  have h : Seq [p] p := Seq.top
  have c := h.first.first.first
  have l : Seq [p] layered := c.first.first.first.first
  have b := (Seq.mp.liftTree Square.compareQuery).mp (Seq.pair l h.second.second.second)
  have u := (Seq.mp.liftTree useColumn).mp (Seq.pair c.second.first
    (Seq.pair h.first.first.second (Seq.pair h.second b)))
  have a := Seq.gen T u (fresh (by decide +kernel))
  have d := Seq.gen F a (fresh (by decide +kernel))
  exact (Seq.gen 3 d (fresh (by decide +kernel))).intro.proof

def fromTicket : Rule ticket Guard.guarded := by
  have h : Seq [ticket] ticket := Seq.top
  have u : Seq [ticket] Guard.guarded := by
    apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide)
    exact (Seq.mp.liftTree allOld).mp (Seq.pair h.first.weak Seq.top)
  exact u.intro.proof

end Recognition

/-- G22. The input trace is clean, as required by C2 on both sides of
    the fixed old-trace boundary. No dirty branch is used. -/
def cleanStep : Rule ticket Guard.guarded := Recognition.fromTicket

end LTF.UG3
