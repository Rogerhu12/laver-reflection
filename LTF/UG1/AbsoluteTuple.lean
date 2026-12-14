import LTF.U1.Boundary

/-! A tuple on a member, with values in a member, is itself in the
ambient limit level. Its restriction to its own domain retains every
pair in its graph, so the bounded graph theorem applies directly. -/
namespace LTF.UG1.Absolute
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def fixed : Rule (maps 52 51 54) (imp Truncated.definition (eq 53 52)) := by
  let Δ := [Truncated.definition,maps 52 51 54]
  have d : Seq Δ Truncated.definition := Seq.top
  have a : Seq Δ (maps 52 51 54) := Seq.top.weak
  have u : Seq Δ (iff (mem 2 53) (conj (mem 2 52) (Truncated.keep 2))) :=
    d.inst 2 (by decide +kernel)
  have b : Seq Δ (imp (mem 2 52) (Truncated.keep 2)) := a.first.first.inst 2 (by decide +kernel)
  have v : Seq Δ (all 2 (iff (mem 2 53) (mem 2 52))) := by
    apply Seq.gen 2 _ (fresh (by decide +kernel))
    exact Seq.pair (Seq.intro (u.first.weak.mp Seq.top).first)
      (Seq.intro (u.second.weak.mp (Seq.pair Seq.top (b.weak.mp Seq.top))))
  have e : Seq Δ (imp (all 2 (iff (mem 2 53) (mem 2 52))) (eq 53 52)) :=
    ((Seq.ax .ext).inst 53 (by decide +kernel)).inst 52 (by decide +kernel)
  exact (e.mp v).intro.intro.proof

def tuple (u n v s : Nat) := imp (Envelope.allCuts u) (imp (mem n u)
  (imp (mem v u) (imp (maps s n v) (mem s u))))

private def inside : Tree (tuple 31 51 54 52) := by
  let Δ := [maps 52 51 54,mem 54 31,mem 51 31,Envelope.allCuts 31]
  have a : Seq Δ (maps 52 51 54) := Seq.top
  have h : Seq Δ (Envelope.allCuts 31) := Seq.top.weak.weak.weak
  have r : Seq Δ TruncatedMap.rangeOn := by
    apply Seq.gen 37 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 38 _ (fresh (by decide +kernel))
    have f : Seq Δ (all 37 (all 38 (imp (query 52 37 38) (mem 38 54)))) :=
      Alpha.convert a.second (by decide +kernel)
    exact f.spec.spec.weak
  have l : Seq Δ (imp (Envelope.tests 31) TruncatedMap.output) := by
    have d := h.spec.spec.spec
    simpa only [change_same] using d
  have k := l.mp (Seq.pair (Seq.pair Seq.top.weak.weak Seq.top.weak)
    (Seq.pair a.first.second r))
  have v : Seq Δ (mem 52 31) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj Truncated.result (Tuple.maps 53 51 54)
    have y : Seq (p::Δ) p := Seq.top
    have e := ((Seq.mp.liftTree fixed).mp a.weak).mp y.first.first
    exact eqMove e y.first.second.first rfl
  exact v.intro.intro.intro.intro.proof

def tupleIn : Tree (all 31 (all 51 (all 54 (all 52 (tuple 31 51 54 52))))) :=
  .generalize _ (.generalize _ (.generalize _ (.generalize _ inside)))

end LTF.UG1.Absolute
