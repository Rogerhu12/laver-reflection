import LTF.HUGE.Rename

/-! A condition is one finite, consistent formula. Extending a
condition by a counterexample to a universal preserves consistency
because the old condition has no free occurrence of the new name. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF span above)
open LTF.HUGE.Rows LTF.HUGE.Finite

def Gives (p a : Fm) := Local plain [p.code] a.code
def Consistent (p : Fm) := ¬ Proved p.neg
variable {p q a b : Fm} {x y : Nat}

theorem assumeSelf (p : Fm) : Gives p p := Local.hyp (typed p)
theorem useProof (p : Fm) (h : Proved a) : Gives p a := Local.leaf (typed a) h

theorem Gives.thenDo (d : Gives p q) (e : Gives q a) : Gives p a := Local.chain d e

theorem Gives.applyTo (f : Gives p (.imp a b)) (d : Gives p a) : Gives p b :=
  Local.app f d (typed b)

theorem Gives.infer (d : Gives p a) (h : Proved (.imp a b)) : Gives p b :=
  Gives.applyTo (useProof p h) d

theorem Gives.generalize (d : Gives p a) (off : p.free x = false) :
    Gives p (.all x a) := by
  have t := Local.discharge (typed p) d
  have g := generalizeAt x t.form t.closed
  have m := Rows.mp (typedAt ((typed p).imp ((typed a).all x))) g
    (distribute x (typed p) (typed a) (clear off))
  exact Gives.infer (assumeSelf p) m

theorem Gives.left (d : Gives p (andF a b)) : Gives p a :=
  Local.left d (typed a) (typed b)

theorem Gives.right (d : Gives p (andF a b)) : Gives p b :=
  Local.right d (typed a) (typed b)

theorem Consistent.excludes (h : Consistent p) (yes : Gives p a) (no : Gives p a.neg) :
    False := h (Local.clash (typed p) yes no).closed

theorem initial (h : ¬Proved a) : Consistent a.neg := by
  intro d
  exact h (Rows.mp (typedAt (typed a)) d (Local.dne (typed a)).closed)

theorem extendYes (h : ¬Gives p a.neg) : Consistent (andF p a) := by
  intro no
  have left : Local plain [a.code,p.code] p.code := .weak _ (assumeSelf p)
  have right : Local plain [a.code,p.code] a.code := .hyp (typed a)
  exact h (Local.clash (typed a) (Local.pair left right)
    (Local.leaf (typed (andF p a)).neg no))

theorem extendNo (h : ¬Gives p a) : Consistent (andF p a.neg) := by
  apply extendYes
  intro d
  exact h (Local.app (Local.dne (typed a)) d (typed a))

theorem back (hy : span a ≤ y) (ne : y ≠ x) :
    Gives (.all y (a.sub x y)) (.all x a) := by
  obtain ⟨ok,r⟩ := fresh hy x
  have g := Gives.infer (assumeSelf _) (inst r)
  exact g.generalize (by simp [Fm.free,drops ok ne])

def Offer (q : Fm) (x : Nat) (a : Fm) :=
  ∃ y : Nat, x < y ∧ span a ≤ y ∧ Gives q (a.sub x y).neg

theorem witness (h : Consistent p) (d : Gives p (.neg (.all x a))) :
    ∃ q, Consistent q ∧ Gives q p ∧ Offer q x a := by
  let y := span p + span a + x + 1
  have hy : span a ≤ y := by unfold y; omega
  have hp : span p ≤ y := by unfold y; omega
  have hi : x < y := by unfold y; omega
  have no : ¬Gives p (a.sub x y) := by
    intro has
    exact h.excludes ((has.generalize (above hp)).thenDo
      (back hy (Nat.ne_of_gt hi))) d
  exact ⟨andF p (a.sub x y).neg,extendNo no,Gives.left (assumeSelf _),
    y,hi,hy,Gives.right (assumeSelf _)⟩

#print axioms back
#print axioms witness
end LTF.HUGE.Standard
