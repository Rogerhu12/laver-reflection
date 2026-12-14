import LTF.TOP3.TrialPeriod

/-! T3-R. Project the actual row-one action to the level immediately
above its output. This is an operation on the given trial, with no
unbounded table supply assumption. -/
namespace LTF.D.Internal.Exact.TrialProject
open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C sameResidue)
open LTF.D.Internal.Projection (link environment powerLt midpointCell)
variable {n : Nat} {Γ : Context n} {s M N x y z : Term n}

private theorem move (h : Proof Γ (tableOK s M))
    (g : Proof Γ (tableOK (Laver.Arith.next y) N))
    (b : Proof Γ (.lt x (Laver.Arith.next y))) (t : Proof Γ (.lt x s))
    (c : Proof Γ (C (two s) M (num 1) (two x) z))
    (v : Proof Γ (valueF s y z)) :
    Proof Γ (C (two (Laver.Arith.next y)) N (num 1) (two x) (two y)) := by
  let r := environment (Laver.Arith.next y) s N M
  have a : Proof Γ (link r ⟨num 1,num 1⟩) :=
    .pair g.snd.fst (.pair h.snd.fst (sameResidue _ _))
  have j : Proof Γ (link r ⟨two x,two x⟩) :=
    .pair (powerLt b) (.pair (powerLt t) (sameResidue _ _))
  exact midpointCell (atLevels v.fst h g) a j c v

private theorem moved (h : Proof Γ (tableOK s M))
    (g : Proof Γ (tableOK (Laver.Arith.next y) N))
    (b : Proof Γ (.lt x (Laver.Arith.next y)))
    (a : Proof Γ (actionF s M (num 1) x y)) :
    Proof Γ (C (two (Laver.Arith.next y)) N (num 1) (two x) (two y)) := by
  let p := Form.and (C (two s.lift) M.lift (num 1) (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) a.snd
  simp only [Form.lift,Step.entrySub,shiftEq]
  have r := Proof.here p (raiseCtx Γ)
  exact move (y := y.lift) (x := x.lift) ((Path.raiseOK h).more p)
    ((Path.raiseOK g).more p) ((shiftLess b).more p) ((shiftLess a.fst).more p) r.fst r.snd

private theorem project (h : Proof Γ (tableOK s M))
    (g : Proof Γ (tableOK (Laver.Arith.next y) N))
    (b : Proof Γ (.lt x (Laver.Arith.next y)))
    (a : Proof Γ (actionF s M (num 1) x y)) :
    Proof Γ (actionF (Laver.Arith.next y) N (num 1) x y) := by
  refine .pair b (.exI (two y) ?_)
  change Proof _ ((Form.and (C (two (Laver.Arith.next y).lift) N.lift (num 1)
    (two x.lift) (var 0)) (valueF (Laver.Arith.next y).lift y.lift (var 0))).inst (two y))
  simp only [Form.inst, Form.and, Form.sub, Step.entrySub, Projection.valueSub,
    two, Term.sub, unplug]
  exact .pair (moved h g b a) (powerValue (selfNext y))

theorem projectRule (s M N x y : Term n) :
    Proof [] (.imp (.and (tableOK s M) (.and (tableOK (Laver.Arith.next y) N)
      (.and (.lt x (Laver.Arith.next y)) (actionF s M (num 1) x y))))
        (actionF (Laver.Arith.next y) N (num 1) x y)) := by
  let h := Proof.here (.and (tableOK s M) (.and (tableOK (Laver.Arith.next y) N)
    (.and (.lt x (Laver.Arith.next y)) (actionF s M (num 1) x y)))) []
  exact .intro (project h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd)

theorem increasingRule (s M N x y : Term n) :
    Proof [] (.imp (.and (tableOK s M) (.and (tableOK (Laver.Arith.next x) N)
      (actionF s M (num 1) x y))) (.lt x y)) := by
  let h := Proof.here (.and (tableOK s M) (.and (tableOK (Laver.Arith.next x) N)
    (actionF s M (num 1) x y))) []
  exact .intro (strictHere h.fst h.snd.snd h.snd.fst)

theorem levelRule (s M y : Term n) :
    Proof [] (.imp (.and (tableOK s M) (.lt y s)) (level (Laver.Arith.next y))) := by
  have h := Proof.here (.and (tableOK s M) (.lt y s)) []
  exact .intro (downTo h.snd (levelIntro h.fst))

end LTF.D.Internal.Exact.TrialProject

namespace LTF.TOP3.Trial
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Exact.TrialProject
open LTF.D.Internal.Supply (tableOK slots)
open LTF.E.Coded.PAQuery (Act sat_action)
variable {M : Type} [Ops M] [IsPA M] {s c k y x t v : M}

theorem tableOne (f : Table s c) : lt (num 1) (pow (num 2) s) := by
  rw [Table,tableOK,sat_and,sat_and] at f
  exact f.2.1

theorem tableBelow (f : Table s c) (b : lt y s) : ∃ t, Table (S y) t := by
  let ρ := ext y (ext c (ext s Fin.elim0))
  have h := sound (levelRule (n := 3) (.var 2) (.var 1) (.var 0)) ρ
  rw [sat,sat_and,tableAt,D.Internal.Exact.level,sat_ex] at h
  obtain ⟨z,hz⟩ := h ⟨f,b⟩
  rw [tableAt,val_lift] at hz
  exact ⟨z,hz⟩

theorem actAbove (f : Table s c) (a : Act s c (num 1) x y) : lt x y := by
  obtain ⟨j,q⟩ := tableBelow f a.1
  let ρ := ext y (ext x (ext j (ext c (ext s Fin.elim0))))
  have h := sound (increasingRule (n := 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,tableAt,sat_action] at h
  exact h ⟨f,q,a⟩

theorem projectAction (f : Table s c) (g : Table (S y) t)
    (a : Act s c (num 1) x y) : Act (S y) t (num 1) x y := by
  let ρ := ext y (ext x (ext t (ext c (ext s Fin.elim0))))
  have h := sound (projectRule (n := 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,tableAt,sat_action] at h
  exact h ⟨f,g,lt_succ.mpr (le_of_lt (actAbove f a)),a⟩

/-- The smaller table has a surviving action at the same input.
In particular the period test still succeeds there. -/
theorem projectMatrix (f : Table s c) (a : Act s c (num 1) x y) (b : le k (S x)) :
    ∃ t, sat (ext t (ext (S y) (ext k Fin.elim0))) matrix.toForm := by
  obtain ⟨_,_,hy,_⟩ := a.2
  obtain ⟨t,g⟩ := tableBelow f hy
  exact ⟨t,periodMatrix g (projectAction f g a) b⟩

#print axioms projectAction
#print axioms projectMatrix
end LTF.TOP3.Trial
