import LTF.HUGE.CompleteDiagram

/-! Truth operations in the completed diagram. The auxiliary name z
allows one argument of an atom to move while the other stays fixed,
even when the two original arguments coincide. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (span)
open LTF.HUGE.Rows LTF.HUGE.Finite
variable {x y i j t : Nat} {p a b : Fm}

theorem specialize (h : Proved p) (safe : p.safe x y = true) :
    Proved (p.sub x y) :=
  Rows.mp (typedAt (typed (p.sub x y))) (generalizeAt x (typed p) h) (inst (compile safe))

private theorem parameter {z : Nat} (a b : Fm) (h : a.safe i j = true)
    (e : a.sub i j = b)
    (ok : (Fm.imp (.eq i j) (.imp a b)).safe z t = true)
    (e' : (Fm.imp (.eq i j) (.imp a b)).sub z t = p) :
    Proved p := by
  have use := subst (compile h)
  rw [e] at use
  rw [← e']
  exact specialize use ok

private theorem changeEq (i j t : Nat) :
    Proved (.imp (.eq i j) (.imp (.eq i t) (.eq j t))) := by
  let z := i + j + 1
  have zi : z ≠ i := by unfold z; omega
  have zj : z ≠ j := by unfold z; omega
  refine parameter (i := i) (j := j) (z := z) (t := t) (.eq i z) (.eq j z) rfl ?_ rfl ?_
  · simp [Fm.sub,zi]
  · simp [Fm.sub,Ne.symm zi,Ne.symm zj]

private theorem changeLeft (i j t : Nat) :
    Proved (.imp (.eq i j) (.imp (.mem i t) (.mem j t))) := by
  let z := i + j + 1
  have zi : z ≠ i := by unfold z; omega
  have zj : z ≠ j := by unfold z; omega
  refine parameter (i := i) (j := j) (z := z) (t := t) (.mem i z) (.mem j z) rfl ?_ rfl ?_
  · simp [Fm.sub,zi]
  · simp [Fm.sub,Ne.symm zi,Ne.symm zj]

private theorem changeRight (i j t : Nat) :
    Proved (.imp (.eq i j) (.imp (.mem t i) (.mem t j))) := by
  let z := i + j + 1
  have zi : z ≠ i := by unfold z; omega
  have zj : z ≠ j := by unfold z; omega
  refine parameter (i := i) (j := j) (z := z) (t := t) (.mem z i) (.mem z j) rfl ?_ rfl ?_
  · simp [Fm.sub,zi]
  · simp [Fm.sub,Ne.symm zi,Ne.symm zj]

namespace Diagram
variable {v : Fm → Prop} (d : Diagram v)
include d

theorem neg (a : Fm) : v a.neg ↔ ¬ v a :=
  ⟨fun n h => d.incompatible h n,fun h => ((d.decides a).resolve_left h).1⟩

theorem imp (a b : Fm) : v (.imp a b) ↔ (v a → v b) := by
  refine ⟨d.applyTo,?_⟩
  intro f
  by_cases h : v a
  · have k : Proved (.imp b (.imp a b)) := builtK (typed b) (typed a)
    exact d.applyTo (d.theoremOf k) (f h)
  have bad : Local plain [a.code,a.neg.code] a.neg.code := .weak _ (Local.hyp (typed a).neg)
  have pr : Proved (.imp a.neg (.imp a b)) :=
    (Local.discharge (typed a).neg (Local.discharge (typed a)
      (Local.explode (typed a) (typed b) bad (Local.hyp (typed a))))).closed
  exact d.applyTo (d.theoremOf pr) ((d.neg a).mpr h)

theorem all (x : Nat) (a : Fm) :
    v (.all x a) ↔ ∀ y, x < y → span a ≤ y → v (a.sub x y) := by
  constructor
  · exact fun p y _ hy => d.applyTo (d.theoremOf (inst (compile (fresh hy x).1))) p
  intro g
  rcases d.decides (.all x a) with h | ⟨_,offer⟩
  · exact h
  obtain ⟨y,hi,lo,n⟩ := offer x a rfl
  exact False.elim (d.incompatible (g y hi lo) n)

theorem eqRefl (i : Nat) : v (.eq i i) := d.theoremOf (refl i)

theorem eqSymm (h : v (.eq i j)) : v (.eq j i) :=
  d.applyTo (d.applyTo (d.theoremOf (changeEq i j i)) h) (d.eqRefl i)

theorem eqTrans (h : v (.eq i j)) (k : v (.eq j t)) : v (.eq i t) :=
  d.applyTo (d.applyTo (d.theoremOf (changeEq j i t)) (d.eqSymm h)) k

theorem transport (h : v (.eq i j)) (k : v (.eq x y)) (p : v (.mem i x)) :
    v (.mem j y) :=
  d.applyTo (d.applyTo (d.theoremOf (changeRight x y j)) k)
    (d.applyTo (d.applyTo (d.theoremOf (changeLeft i j x)) h) p)

theorem aliasAbove (i n : Nat) : ∃ j, n < j ∧ v (.eq j i) := by
  let x := i + n + 1
  have ne : i ≠ x := by unfold x; omega
  let a := Fm.neg (.eq x i)
  have denied : ¬ v (.all x a) := by
    intro h
    have t := d.applyTo (d.theoremOf (inst (compile (a := a) (x := x) (y := i) rfl))) h
    have b : v (.neg (.eq i i)) := by simpa [a,Fm.sub] using t
    exact d.incompatible (d.eqRefl i) b
  obtain ⟨j,hi,_,m⟩ := ((d.decides (.all x a)).resolve_left denied).2 x a rfl
  refine ⟨j,by unfold x at hi; omega,?_⟩
  have p := (d.neg _).mp m
  simp only [a,Fm.sub,ite_eq_right ne] at p
  exact Classical.byContradiction fun h => p ((d.neg _).mpr h)

#print axioms all
#print axioms transport
#print axioms aliasAbove
end Diagram
end LTF.HUGE.Standard
