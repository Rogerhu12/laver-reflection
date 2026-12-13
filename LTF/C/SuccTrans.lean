import LTF.C.RankRule

/-! A transitive set has a transitive successor containing it.
The successor is specified by the pure membership formula used in infinity. -/
namespace LTF.C.Hilbert.SuccTrans
open Formula
open RankRule (D)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ctx := [succAt 30 D, transitive 30]

/-- Every element of an element of the successor is in the old set. -/
private def inside : Seq (mem 2 1 :: mem 1 D :: ctx) (mem 2 30) := by
  let Δ := mem 2 1 :: mem 1 D :: ctx
  have a : Seq Δ (mem 2 1) := Seq.top
  have b : Seq Δ (mem 1 D) := Seq.top.weak
  have s : Seq Δ (succAt 30 D) := Seq.top.weak.weak
  have t : Seq Δ (transitive 30) := Seq.top.weak.weak.weak
  have u : Seq Δ (iff (mem 1 D) (imp (neg (mem 1 30)) (eq 1 30))) :=
    s.inst 1 (by decide)
  have old : Seq (mem 1 30 :: Δ) (mem 2 30) :=
    (t.spec.weak.mp Seq.top).spec.mp a.weak
  have n : Seq (neg (mem 2 30) :: Δ) (neg (mem 1 30)) :=
    Seq.deny (old.intro.weak.weak.mp Seq.top) Seq.top.weak
  have e := (u.first.mp b).weak.mp n
  have v : Seq (neg (mem 2 30) :: Δ) (mem 2 30) := eqMove e a.weak rfl
  exact Seq.raa v Seq.top

def transfer : Tree (imp (transitive 30) (imp (succAt 30 D)
    (conj (transitive D) (mem 30 D)))) := by
  have s : Seq ctx (succAt 30 D) := Seq.top
  have k : Seq ctx (iff (mem 30 D) (imp (neg (mem 30 30)) (eq 30 30))) :=
    s.inst 30 (by decide)
  have contains := k.second.mp (Seq.intro (Seq.ax (.refl 30)))
  have u : Seq ctx (iff (mem 2 D) (imp (neg (mem 2 30)) (eq 2 30))) :=
    s.inst 2 (by decide)
  have tr : Seq ctx (transitive D) := by
    apply Seq.gen 1 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    exact u.second.weak.weak.mp (Seq.intro (Seq.boom inside.weak Seq.top))
  exact (Seq.pair tr contains).intro.intro.proof

end LTF.C.Hilbert.SuccTrans
