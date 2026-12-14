import LTF.B.FromTape.Syntax
import LTF.B.FromTape.Absence

/-! Instantiating a binder with its own variable passes the capture
check. At a binder of this name the scan stops. At a different binder
both name comparisons fail, and the recursive answer is sufficient. -/
namespace LTF.B.FromTape.Self
open LTF.A.Model
open LTF.B.HeadCheck LTF.B.FromTape.Scan

variable {M : Type} [Ops M]

private def Good (n w : M) := Syntax.Formed n → w = num 1

private def step : Raw.A :=
  let X := Raw.A.id.hd.hd
  let Y := Raw.A.id.hd.tl
  let N := Raw.A.id.tl.hd
  let i := N.tl.hd
  let a := N.tl.tl.hd
  let p := Raw.A.id.tl.tl.hd
  let q := Raw.A.id.tl.tl.tl
  let o := Raw.A.lit 0
  let t := Raw.A.lit 1
  let under := Raw.A.ite i X t (Raw.A.ite i Y
    (Raw.A.ite (Raw.A.comp Raw.free (Raw.A.pair X a)) t o q) q)
  Raw.A.ite N.hd o t (Raw.A.ite N.hd t t (Raw.A.ite N.hd (.lit 2) p
    (Raw.A.ite N.hd (.lit 3) (.ite p t q o) under)))

variable [IsPA M]

private theorem diff (i j : Nat) (h : i ≠ j) : (num i : M) ≠ num j :=
  fun e => h (num_inj.mp e)

private theorem onFormula {n u v g h : M} (x : M) (fd : Fold.Fields n u v)
    (p : Good u g) (q : Good v h) (seen : Syntax.Formed n) :
    Runs step (pair (pair x x) (pair n (pair g h))) (num 1) := by
  have run := idRun (pair (pair x x) (pair n (pair g h)))
  have xx := hdRun (hdRun run)
  have yy := tlRun (hdRun run)
  have nn := hdRun (tlRun run)
  have rr := tlRun (tlRun run)
  dsimp only [step]
  rcases Syntax.unfolded seen with ⟨i,j,t⟩ | ⟨a,rfl,ha⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨i,a,rfl,ha⟩
  · rcases t with rfl | rfl
    · exact ifPos (hdRun nn) (litRun 0 _) (litRun 1 _)
    · exact ifNeg (hdRun nn) (litRun 0 _) (diff 1 0 (by decide))
        (ifPos (hdRun nn) (litRun 1 _) (litRun 1 _))
  · have eu := fd.1 (num 2) a (num 0) rfl
    subst u
    have eg := p ha
    subst g
    have k := hdRun nn
    exact ifNeg k (litRun 0 _) (diff 2 0 (by decide))
      (ifNeg k (litRun 1 _) (diff 2 1 (by decide))
        (ifPos k (litRun 2 _) (hdRun rr)))
  · have eu := fd.1 (num 3) a (pair b (num 0)) rfl
    have ev := fd.2 (num 3) a b (num 0) rfl
    subst u v
    have eg := p ha
    have eh := q hb
    subst g h
    have k := hdRun nn
    exact ifNeg k (litRun 0 _) (diff 3 0 (by decide))
      (ifNeg k (litRun 1 _) (diff 3 1 (by decide))
        (ifNeg k (litRun 2 _) (diff 3 2 (by decide))
          (ifPos k (litRun 3 _) (ifPos (hdRun rr) (litRun 1 _) (tlRun rr)))))
  · have k := hdRun nn
    refine ifNeg k (litRun 0 _) (diff 4 0 (by decide))
      (ifNeg k (litRun 1 _) (diff 4 1 (by decide))
        (ifNeg k (litRun 2 _) (diff 4 2 (by decide))
          (ifNeg k (litRun 3 _) (diff 4 3 (by decide)) ?_)))
    have ii := hdRun (tlRun nn)
    by_cases e : i = x
    · subst i
      exact ifPos ii xx (litRun 1 _)
    have ev := fd.2 (num 4) i a (num 0) rfl
    subst v
    have eh := q ha
    subst h
    exact ifNeg ii xx e (ifNeg ii yy e (tlRun rr))

private theorem algebra (x : M) : Fold.AlgebraP step (pair x x) Good := by
  intro n u v _ fd g h p q
  by_cases s : Syntax.Formed n
  · exact ⟨num 1,onFormula x fd p q s,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := total step (pair (pair x x) (pair n (pair g h)))
  exact ⟨w,hw,fun t => (s t).elim⟩

theorem safe {n : M} (h : Syntax.Formed n) (x : M) :
    Runs Raw.safe (pair x (pair x n)) (num 1) := by
  have dp : Definable₂ (Good (M := M)) := by
    have hd := Syntax.formed_def (M := M)
    unfold Definable₂ Good
    definable
  have base : Good (num 0 : M) (num 0) := fun h0 => (Syntax.zero h0).elim
  have r := idRun (pair x (pair x n))
  obtain ⟨w,hw,p⟩ := Fold.evaluateP dp base (algebra x)
    (pairRun (hdRun r) (hdRun (tlRun r))) (tlRun (tlRun r))
  have e := p h
  subst w
  exact hw

end LTF.B.FromTape.Self
