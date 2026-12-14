import LTF.TOP3.StackRules

/-! Removing the final guard exposes exactly the step and
movement in the preceding order. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

theorem pushStep : Push (S i) (pair x g) (pair y h) ↔ Push i x y ∧ le g h := by
  unfold Push
  rw [more]
  constructor
  · rintro ⟨u,v,r,_,x',y',g',h',e,rfl,l⟩
    obtain ⟨f,k⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    obtain ⟨rfl,rfl⟩ := pair_inj k
    exact ⟨r,l⟩
  rintro ⟨r,l⟩
  exact ⟨_,_,r,r,_,_,_,_,rfl,rfl,l⟩

theorem walkStep : Walk (S i) n (pair x g) (pair y h) ↔
    h = advance n g ∧ Walk i (ticks n g) x y := by
  unfold Walk
  rw [more]
  constructor
  · rintro ⟨u,v,r,_,n',x',y',g',h',t,e,rfl,f,p⟩
    obtain ⟨en,a⟩ := pair_inj e
    obtain ⟨b,c⟩ := pair_inj a
    obtain ⟨ex,eg⟩ := pair_inj b
    obtain ⟨ey,eh⟩ := pair_inj c
    subst n' x' y' g' h'
    have eq : h = advance n g := succ_inj (p.trans (clock n g).symm)
    have et : t = ticks n g := add_left_cancel (f.symm.trans eq)
    subst t
    exact ⟨eq,r⟩
  rintro ⟨rfl,p⟩
  exact ⟨_,_,p,p,n,x,y,g,_,ticks n g,rfl,rfl,rfl,clock n g⟩

theorem livePair : Live K (S i) (pair x g) ↔
    Live K i x ∧ ∃ y, Live K i y ∧ Walk i g x y := by
  rw [liveStep]
  constructor
  · rintro ⟨a,b,y,t,p,q,w⟩
    obtain ⟨rfl,rfl⟩ := pair_inj t
    exact ⟨p,y,q,w⟩
  rintro ⟨p,y,q,w⟩
  exact ⟨x,g,y,rfl,p,q,w⟩

theorem ticksLarge (n g : M) : le n (ticks n g) := by
  have h := add_le_add_left (succ_le_of_lt (lt_two_pow_self n)) g
  apply le_of_not_lt
  intro bad
  have low : lt (S (advance n g)) (add g (S n)) := by
    rw [add_succ]
    exact succ_lt_succ (add_lt_add_left bad g)
  rw [clock] at low
  have b : le g (mul g (pow (num 2) n)) := le_mul_of_pos_right g (two_pow_pos n)
  have p : le (add g (pow (num 2) n)) (mul (S g) (pow (num 2) n)) := by
    rw [succ_mul]
    exact add_le_add_right b _
  exact not_lt_of_le (le_trans h p) low

#print axioms walkStep
#print axioms ticksLarge
end LTF.TOP3.Command.Age.Stack
