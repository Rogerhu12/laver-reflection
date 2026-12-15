import LTF.HUGE.Condition

/-! Decide one formula at each natural-number stage, adding a fresh
counterexample whenever a universal formula is rejected. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (andF span)
open LTF.HUGE.Rows LTF.HUGE.Finite

def Settled (p a : Fm) := Gives p a ∨
  (Gives p a.neg ∧ ∀ x b, a = .all x b → Offer p x b)

def Stage := {p : Fm // Consistent p}

theorem extendStage (p : Stage) (a : Fm) :
    ∃ q : Stage, Gives q.val p.val ∧ Settled q.val a := by
  by_cases bad : Gives p.val a.neg
  · cases a with
    | all x b =>
      obtain ⟨q,h,old,offer⟩ := witness p.property bad
      refine ⟨⟨q,h⟩,old,.inr ⟨old.thenDo bad,?_⟩⟩
      intro i b' e
      cases e
      exact offer
    | _ =>
      exact ⟨p,assumeSelf _,.inr ⟨bad,by intro i b e; cases e⟩⟩
  exact ⟨⟨andF p.val a,extendYes bad⟩,Gives.left (assumeSelf _),
    .inl (Gives.right (assumeSelf _))⟩

def visit (n : Nat) : Fm := (Fm.decode n).getD (.eq 0 0)
theorem visited (a : Fm) : visit a.code = a := by simp [visit]

noncomputable def stages (p : Stage) : Nat → Stage
  | 0 => p
  | n+1 => Classical.choose (extendStage (stages p n) (visit n))

theorem nextStage (p : Stage) (n : Nat) :
    Gives (stages p (n+1)).val (stages p n).val ∧
    Settled (stages p (n+1)).val (visit n) := by
  rw [stages]
  exact Classical.choose_spec (extendStage _ _)

theorem extendsEarlier (p : Stage) {i j : Nat} (h : i ≤ j) :
    Gives (stages p j).val (stages p i).val := by
  induction h with
  | refl => exact assumeSelf _
  | step _ ih => exact (nextStage p _).1.thenDo ih

def InDiagram (p : Stage) (a : Fm) := ∃ n, Gives (stages p n).val a

structure Diagram (v : Fm → Prop) : Prop where
  theoremOf : ∀ {a}, Proved a → v a
  applyTo : ∀ {a b}, v (.imp a b) → v a → v b
  incompatible : ∀ {a}, v a → v a.neg → False
  decides : ∀ a, v a ∨ (v a.neg ∧ ∀ x b, a = .all x b →
    ∃ y, x < y ∧ span b ≤ y ∧ v (b.sub x y).neg)

theorem common {p : Stage} {a b : Fm} (u : InDiagram p a) (v : InDiagram p b) :
    ∃ q : Stage, Gives q.val a ∧ Gives q.val b ∧ ∃ i, q = stages p i := by
  obtain ⟨i,h⟩ := u
  obtain ⟨j,k⟩ := v
  exact ⟨stages p (max i j),(extendsEarlier p (Nat.le_max_left i j)).thenDo h,
    (extendsEarlier p (Nat.le_max_right i j)).thenDo k,_,rfl⟩

theorem complete (p : Stage) : Diagram (InDiagram p) := by
  constructor
  · exact fun {_} d => ⟨0,useProof _ d⟩
  · intro a b f x
    obtain ⟨_,h,k,i,rfl⟩ := common f x
    exact ⟨i,h.applyTo k⟩
  · intro a yes no
    obtain ⟨s,h,k,_⟩ := common yes no
    exact s.property.excludes h k
  · intro a
    have e := (nextStage p a.code).2
    rw [visited] at e
    rcases e with pos | ⟨neg,extra⟩
    · exact .inl ⟨_,pos⟩
    refine .inr ⟨⟨_,neg⟩,?_⟩
    intro x b eq
    obtain ⟨y,hi,lo,g⟩ := extra x b eq
    exact ⟨y,hi,lo,_,g⟩

theorem rejects {a : Fm} (h : ¬Proved a) :
    ∃ v, Diagram v ∧ ¬v a := by
  let p : Stage := ⟨a.neg,initial h⟩
  have d := complete p
  have n : InDiagram p a.neg := ⟨0,by rw [stages]; exact assumeSelf a.neg⟩
  exact ⟨_,d,fun e => d.incompatible e n⟩

#print axioms rejects
end LTF.HUGE.Standard
