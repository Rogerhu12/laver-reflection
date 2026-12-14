import LTF.B.FromTape.Fold
import LTF.B.FromTape.SourceRows

/-! The free-variable test at a binder of the tested name returns
zero regardless of the code in the body. -/
namespace LTF.B.FromTape.Bound
open LTF.A.Model
open LTF.B.HeadCheck LTF.B.FromTape.Scan
variable {M : Type} [Ops M]

private def step : Raw.A :=
  let X := Raw.A.id.hd
  let N := Raw.A.id.tl.hd
  let i := N.tl.hd
  let j := N.tl.tl.hd
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let o := Raw.A.lit 0
  let t := Raw.A.lit 1
  let atom := Raw.A.ite (Raw.A.ite X i t o) t t (Raw.A.ite X j t o)
  let under := Raw.A.ite (Raw.A.ite X i o t) t q o
  Raw.A.ite N.hd o atom (Raw.A.ite N.hd t atom
    (Raw.A.ite N.hd (.lit 2) p (Raw.A.ite N.hd (.lit 3) (.ite p t t q) under)))

private def Good (x a n w : M) := n = Source.allS x a → w = num 0

variable [IsPA M]

private theorem diff (i j : Nat) (h : i ≠ j) : (num i : M) ≠ num j :=
  fun e => h (num_inj.mp e)

private theorem under (x a g h : M) :
    Runs step (pair x (pair (Source.allS x a) (pair g h))) (num 0) := by
  have run := idRun (pair x (pair (Source.allS x a) (pair g h)))
  have n := hdRun (tlRun run)
  have k := hdRun n
  dsimp only [step]
  refine ifNeg k (litRun 0 _) (diff 4 0 (by decide))
    (ifNeg k (litRun 1 _) (diff 4 1 (by decide))
      (ifNeg k (litRun 2 _) (diff 4 2 (by decide))
        (ifNeg k (litRun 3 _) (diff 4 3 (by decide)) ?_)))
  exact ifNeg (ifPos (hdRun run) (hdRun (tlRun n)) (litRun 0 _))
    (litRun 1 _) (diff 0 1 (by decide)) (litRun 0 _)

private theorem algebra (x a : M) : Fold.AlgebraP step x (Good x a) := by
  intro n _ _ _ _ g h _ _
  by_cases e : n = Source.allS x a
  · subst n
    exact ⟨num 0,under x a g h,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := total step (pair x (pair n (pair g h)))
  exact ⟨w,hw,fun t => (e t).elim⟩

theorem free (x a : M) : Runs Raw.free (pair x (Source.allS x a)) (num 0) := by
  have dp : Definable₂ (Good x a) := by
    unfold Definable₂ Good
    definable
  have r := idRun (pair x (Source.allS x a))
  obtain ⟨w,hw,p⟩ := Fold.evaluateP dp (fun _ => rfl) (algebra x a) (hdRun r) (tlRun r)
  have e := p rfl
  subst w
  exact hw

end LTF.B.FromTape.Bound
