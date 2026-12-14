import LTF.TOP3.StackView

/-! Each time the newest guard is taken off, the old interval
left after compression has length reserve n g. A replacement on
that interval can be returned with the very same initial guard. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def Recover (K i j n x z : M) :=
  ∃ u v, Live K (add i j) u ∧ Live K (add i j) v ∧ Push (add i j) x u ∧
    Walk (add i j) n u v ∧ View j u z

theorem recoverNext (a : Recover K i j (reserve n g) x z) :
    Recover K i (S j) n (pair x g) z := by
  obtain ⟨u,v,b,c,q,w,d⟩ := a
  obtain ⟨f,y,h,t⟩ := (roomNext (n := n) (g := g) b).mp ⟨v,c,w⟩
  unfold Recover
  rw [add_succ]
  exact ⟨_,y,f,h,pushStep.mpr ⟨q,le_refl _⟩,t,viewNext.mpr d⟩

def Preserves (K i j : M) :=
  ∀ x y a b, Live K (add i j) x → Live K (add i j) y →
    View j x a → View j y b → Push (add i j) x y → Push i a b

def Projects (K i j : M) :=
  ∀ x y a b n, Live K (add i j) x → Live K (add i j) y →
    View j x a → View j y b → Walk (add i j) (S n) x y →
    ∃ m, Walk i (S m) a b ∧
      ∀ z t, Live K i z → Live K i t → Push i a z → Walk i m z t → Recover K i j n x z

theorem preservesDef (K i : M) : Definable (Preserves K i) := by
  unfold Definable Preserves
  repeat' first
    | apply dpView
    | apply dpPush
    | apply app₂ (liveDef K)
    | apply dp_all
    | apply dp_imp
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem projectsDef (K i : M) : Definable (Projects K i) := by
  unfold Definable Projects Recover S
  repeat' first
    | apply dpView
    | apply dpPush
    | apply app₂ (liveDef K)
    | apply app₄ walkDef
    | apply dp_all
    | apply dp_ex
    | apply dp_and
    | apply dp_imp
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem preserves (K i j : M) : Preserves K i j := by
  apply induction_on j (preservesDef K i)
  · intro x y a b _ _ p q w
    rw [add_zero,viewZero.mp p,viewZero.mp q] at w
    exact w
  intro j ih x y a b lx ly p q w
  rw [add_succ] at lx ly w
  obtain ⟨u,g,_,rfl,c,_⟩ := liveStep.mp lx
  obtain ⟨v,h,_,rfl,d,_⟩ := liveStep.mp ly
  exact ih u v a b c d (viewNext.mp p) (viewNext.mp q) (pushStep.mp w).1

theorem projects (K i j : M) : Projects K i j := by
  apply induction_on j (projectsDef K i)
  · intro x y a b n _ _ p q w
    rw [add_zero,viewZero.mp p,viewZero.mp q] at w
    refine ⟨n,w,?_⟩
    intro z t u v g k
    unfold Recover
    rw [add_zero,viewZero.mp p]
    exact ⟨_,_,u,v,g,k,viewZero.mpr rfl⟩
  intro j ih x y a b n lx ly p q w
  rw [add_succ] at lx ly w
  obtain ⟨u,g,_,rfl,c,_⟩ := liveStep.mp lx
  obtain ⟨v,h,_,rfl,d,_⟩ := liveStep.mp ly
  have f := (walkStep.mp w).2
  rw [ticksSucc] at f
  obtain ⟨m,k,restore⟩ := ih u v a b _ c d (viewNext.mp p) (viewNext.mp q) f
  exact ⟨m,k,fun z t s₁ s₂ h e => recoverNext (restore z t s₁ s₂ h e)⟩

#print axioms preserves
#print axioms projects
end LTF.TOP3.Command.Age.Stack
