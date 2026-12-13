import LTF.UG2.Separate

/-! G08. The defining predicate tests the actual restriction and a
single value on gamma. No requirement on the rest of the graph is added. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Relation (fresh)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Pool

def collect : Tree (ex Height.pool poolLaw) := by
  let p := eligible 0
  have b : 84 < p.domain := by
    simp only [p,eligible,ex,domain,bound]
    omega
  have d := Separate.atNames p 84 Height.pool (by decide) (by decide) (by decide)
    b (by unfold Height.pool; omega) (by decide)
  let a := Separate.test p 84 Height.pool
  have h : Seq [a] a := Seq.top
  have v : Seq [a] (iff (mem 110 Height.pool) (conj (mem 110 84) (eligible 110))) :=
    h.inst 110 (by decide)
  have t : Seq [a] poolLaw := Seq.gen 110 v (fresh (by decide))
  exact (Stage.liftEx Height.pool t.intro.proof).mp d

end Pool

def pool : Rule frame (ex Height.pool poolData) := by
  have e : Seq [frame] (ex Height.pool poolLaw) := Seq.mp.liftTree Pool.collect
  have v : Seq [poolLaw,frame] poolData := Seq.pair Seq.top.weak Seq.top
  exact (Seq.obtainEx e (Seq.witness Height.pool v) (fresh (by decide))
    (by simp [ex,occurs])).intro.proof

end LTF.UG2
