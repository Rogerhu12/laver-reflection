import LTF.C.ChainTail
import LTF.C.Right

/-! Convert graph queries before giving slot 16 to the right-power induction.
In a query that slot still binds the ordered pair witness. -/
namespace LTF.C.Hilbert.PointEdges
open Formula EntryCanon
open Descent (edge)

def below := all 25 (all 26 (imp (query 51 25 26) (mem 26 27)))
def points := all 24 (all 25 (imp (succAt 24 25) (all 26 (imp (query 51 25 26)
  (ex 28 (conj (query 51 24 28) (query 53 28 26)))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula}

private def entries : Seq Γ (all 20 (all 21 (all 22
    (iff (query 20 21 22) (edge 20 21 22))))) :=
  Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 canonical)))

private def current : Seq Γ (iff (query 51 25 26) (edge 51 25 26)) :=
  (((entries (Γ:=Γ)).inst 51 (by decide)).inst 25 (by decide)).inst 26 (by decide)

private def previous : Seq Γ (iff (query 51 24 28) (edge 51 24 28)) :=
  (((entries (Γ:=Γ)).inst 51 (by decide)).inst 24 (by decide)).inst 28 (by decide)

private def image : Seq Γ (iff (query 53 28 26) (edge 53 28 26)) :=
  (((entries (Γ:=Γ)).inst 53 (by decide)).inst 28 (by decide)).inst 26 (by decide)

private def range := all 25 (all 26 (imp (edge 51 25 26) (mem 26 27)))
private def pairQuery := conj (query 51 24 28) (query 53 28 26)
private def pairEdge := conj (edge 51 24 28) (edge 53 28 26)
private def chain := all 24 (all 25 (imp (succAt 24 25) (all 26 (imp (edge 51 25 26)
  (ex 28 pairEdge)))))
private def input := conj below points

private def rangeProof : Seq [input] range := by
  have h : Seq [input] input := Seq.top
  apply Seq.gen 25 _ (fresh (by decide))
  apply Seq.gen 26 _ (fresh (by decide))
  apply Seq.intro
  exact h.first.spec.spec.weak.mp (current.second.mp Seq.top)

private def chainProof : Seq [input] chain := by
  apply Seq.gen 24 _ (fresh (by decide))
  apply Seq.gen 25 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 26 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [edge 51 25 26,succAt 24 25,input]
  have h : Seq Δ input := Seq.top.weak.weak
  have e : Seq Δ (ex 28 pairQuery) :=
    (h.second.spec.spec.mp Seq.top.weak).spec.mp (current.second.mp Seq.top)
  apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
  have a : Seq (pairQuery::Δ) pairQuery := Seq.top
  exact Seq.witness 28 (Seq.pair (previous.first.mp a.first) (image.first.mp a.second))

def derive : Tree (imp (conj below points) (conj Right.below Right.points)) := by
  have b : Seq [input] Right.below := Alpha.convert rangeProof (by decide)
  have p : Seq [input] Right.points := Alpha.convert chainProof (by decide +kernel)
  exact (Seq.pair b p).intro.proof

def endpoint : Tree (imp (query 51 30 33) (Descent.edge 51 30 33)) := by
  have a : Seq [] (iff (query 51 30 33) (edge 51 30 33)) :=
    (((entries (Γ:=[])).inst 51 (by decide)).inst 30 (by decide)).inst 33 (by decide)
  exact a.first.proof

end LTF.C.Hilbert.PointEdges
