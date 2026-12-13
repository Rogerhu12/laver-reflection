import LTF.UG2.Canonical
import LTF.UG2.LocalTruth
import LTF.UG2.LowComparison

/-! G14. Move the local comparison to the parameters of the right-hand
map. The ambient elementary formula is first expressed over 120 names.
The slots 107 and 108 are then free for the incoming target and graph. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open OpenB (read)
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

private def ambient (f u v : Fin 120) :=
  read (LTF.B.EmbeddingFormula.elementary f u v)
private def part (u v f x y g : Nat) :=
  conj (conj (mem x u) (all 37 (imp (mem 37 x) (mem 37 u))))
    (conj (all 37 (imp (mem 37 y) (mem 37 v)))
      (conj (query f x y) (conj (conj (Arity.graph g x) (Arity.agreesOn g f x))
        (Tuple.maps g x y))))
private def given (u v f : Fin 120) (x y g : Nat) :=
  conj (ambient f u v) (part u.val v.val f.val x y g)

private def compare (x y g : Fin 104) := all 100 (imp Arity.natural (ex 101 (ex 102 (ex 103
  (conj Arity.language
    (conj (read (LTF.B.EmbeddingFormula.tarski (100 : Fin 104) x 101 102))
      (conj (read (LTF.B.EmbeddingFormula.tarski (100 : Fin 104) y 101 103))
        (read (LTF.B.EmbeddingFormula.agreement g 100 x y 101 102 103)))))))))

private def start : Rule (given 84 85 86 30 91 53) (compare 30 91 53) := by
  let p := given 84 85 86 30 91 53
  have h : Seq [p] p := Seq.top
  have a : Seq [p] Arity.original :=
    (Seq.mp.liftTree (Canonical.verified (ambient 86 84 85) Arity.original
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp h.first
  exact ((Seq.mp.liftTree Arity.restrict).mp (Seq.pair a h.second)).intro.proof

private def aligned {p q : Formula} (d : Seq [] p)
    (hp : p.bound ≤ 512) (hq : q.bound ≤ 512)
    (e : Canonical.check 512 p q = true) : Tree q :=
  ((Seq.mp.liftTree (Δ := []) (Canonical.verified p q hp hq e)).mp d).proof

private def atGraph : Rule (given 84 85 86 68 73 74) (compare 68 73 74) := by
  have d := Seq.mp.liftTree (Δ := []) (.generalize 30 (.generalize 91 (.generalize 53 start)))
  have k := ((d.inst 68 (by decide +kernel)).inst 73 (by decide +kernel)).inst 74
    (by decide +kernel)
  exact aligned k (by decide +kernel) (by decide +kernel) (by decide +kernel)

def localEvidence := given 30 107 108 68 73 74

def compareLevels : Rule localEvidence comparisonClause := by
  have d := Seq.mp.liftTree (Δ := []) (.generalize 84 (.generalize 85 (.generalize 86 atGraph)))
  have k := ((d.inst 30 (by decide +kernel)).inst 107 (by decide +kernel)).inst 108
    (by decide +kernel)
  exact aligned k (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LTF.UG2.LowProof
