import LTF.C.IdentityDiagonal

/-! The sequence may first be read in the full embedding. Use only
the predecessor entry, which lies strictly below gamma, to move its
edge to the restricted graph used by Right.points. -/
namespace LTF.C.Hilbert.RestrictedPoints
open Formula
open Descent (edge)
open IdentityDiagonal (inside rankData)

def mapAt := all 94 (imp (mem 94 30) (all 96 (iff (edge Right.F 94 96) (edge 86 94 96))))
def fullPoints := Right.points.change Right.F 86
private def raw := conj (edge Right.U 4 14) (edge 86 14 16)
private def ctx := [edge Right.U 5 16,succAt 4 5,fullPoints,Right.below,mapAt,inside]

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def transfer : Tree (imp inside (imp mapAt (imp Right.below (imp fullPoints Right.points)))) := by
  have h : Seq ctx fullPoints := Seq.top.weak.weak
  have k : Seq ctx Right.below := Seq.top.weak.weak.weak
  have a : Seq ctx mapAt := Seq.top.weak.weak.weak.weak
  have c : Seq ctx inside := Seq.top.weak.weak.weak.weak.weak
  have r : Seq ctx (ex 14 raw) := (h.spec.spec.mp Seq.top.weak).spec.mp Seq.top
  have l : Seq ctx (imp (edge Right.U 4 14) (mem 14 Right.γ)) :=
    (k.inst 4 (by decide)).inst 14 (by decide)
  have j : Seq ctx (imp (mem 14 30) (all 96 (iff (edge Right.F 14 96) (edge 86 14 96)))) :=
    a.inst 14 (by decide)
  have i : Seq ctx (imp (mem 14 Right.γ) (mem 14 30)) := c.inst 14 (by decide)
  have u : Seq ctx (ex 14 Right.prevPoint) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    have p : Seq (raw::ctx) raw := Seq.top
    have d := i.weak.mp (l.weak.mp p.first)
    have z : Seq (raw::ctx) (iff (edge Right.F 14 16) (edge 86 14 16)) :=
      (j.weak.mp d).inst 16 (by decide)
    exact Seq.witness 14 (Seq.pair p.first (z.second.mp p.second))
  have y := Seq.gen 16 u.intro (fresh (by decide))
  have z := Seq.gen 5 y.intro (fresh (by decide))
  exact (Seq.gen 4 z (fresh (by decide))).intro.intro.intro.intro.proof

def derive : Tree (imp rankData (imp mapAt (imp Right.below (imp fullPoints Right.points)))) := by
  have h : Seq [rankData] inside := ⟨IdentityDiagonal.level⟩
  exact ((Seq.mp.liftTree transfer).mp h).intro.proof

#print axioms derive
end LTF.C.Hilbert.RestrictedPoints
