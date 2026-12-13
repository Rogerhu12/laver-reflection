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
    (Seq.mp.liftTree (Alpha.sound 144 (ambient 86 84 85) Arity.original
      (by decide +kernel))).mp h.first
  exact ((Seq.mp.liftTree Arity.restrict).mp (Seq.pair a h.second)).intro.proof

private def atDomain : Rule (given 84 85 86 68 91 53) (compare 68 91 53) := by
  have d : Seq [] (all 30 (imp (given 84 85 86 30 91 53) (compare 30 91 53))) :=
    ⟨.generalize 30 start⟩
  exact (d.inst 68 (by decide +kernel)).proof

private def atTarget : Rule (given 84 85 86 68 73 53) (compare 68 73 53) := by
  have d : Seq [] (all 91 (imp (given 84 85 86 68 91 53) (compare 68 91 53))) :=
    ⟨.generalize 91 atDomain⟩
  exact (d.inst 73 (by decide +kernel)).proof

private def atGraph : Rule (given 84 85 86 68 73 74) (compare 68 73 74) := by
  have d : Seq [] (all 53 (imp (given 84 85 86 68 73 53) (compare 68 73 53))) :=
    ⟨.generalize 53 atTarget⟩
  exact (d.inst 74 (by decide +kernel)).proof

private def atSource : Rule (given 30 85 86 68 73 74) (compare 68 73 74) := by
  have d : Seq [] (all 84 (imp (given 84 85 86 68 73 74) (compare 68 73 74))) :=
    ⟨.generalize 84 atGraph⟩
  exact (d.inst 30 (by decide +kernel)).proof

private def atImage : Rule (given 30 107 86 68 73 74) (compare 68 73 74) := by
  have d : Seq [] (all 85 (imp (given 30 85 86 68 73 74) (compare 68 73 74))) :=
    ⟨.generalize 85 atSource⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def atOriginal : Rule (given 30 107 108 68 73 74) (compare 68 73 74) := by
  have d : Seq [] (all 86 (imp (given 30 107 86 68 73 74) (compare 68 73 74))) :=
    ⟨.generalize 86 atImage⟩
  exact (d.inst 108 (by decide +kernel)).proof

def localEvidence := given 30 107 108 68 73 74

def compareLevels : Rule localEvidence comparisonClause :=
  cut atOriginal (Alpha.sound 144 (compare 68 73 74) comparisonClause (by decide +kernel))

end LTF.UG2.LowProof