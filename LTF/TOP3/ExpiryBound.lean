import LTF.TOP3.ExpiryReduce

/-! Every admitted name has a representative with the same marker
and the required smaller grade. Both directions of membership are
proved before the representative is used. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Family)
variable (g : Graded P raw rank s)

include g

theorem reduced (p : Env.Finite P b) (n : M) : Reduced p raw rank n := by
  apply strong_induction_on n (reducedDef g p)
  intro i prior E U x e o
  obtain ⟨sm,l,a,w⟩ := o.unpack
  have bound := lt_succ.mp l
  rcases w with old|⟨d,c,base,eq,f,sel,test⟩
  · exact ⟨x,o,mirrorRefl g p a,by rw [old]; exact zero_le _⟩
  have same : d = E := add_right_cancel eq
  subst d
  rcases zero_le (rank x) with pos|z
  · have small := lt_trans (lt_succ_self _) sm
    have t := allowancePos small bound
    rw [e] at t
    obtain ⟨k,rfl⟩ := pos_is_succ t
    obtain ⟨y,r,v,new⟩ := buildCopy g p f bound base sm e
    refine ⟨y,v,?_,Or.inr r⟩
    apply introduceMirror g
    refine ⟨sm,a,new.1,.inr ⟨pos,by rw [r]; exact zero_lt_succ _,?_⟩⟩
    intro j u row b m
    have low := le_trans (T.act_mono (le_of_lt (lt_succ_self E))) b
    constructor
    · intro z yes
      have hit := (sel.2 _ _ _ row b m).mp yes
      obtain ⟨w,h,t⟩ := copyAt f bound small test e prior hit
      exact ⟨w,(new.2 _ _ _ row b m).mpr h,Mirror.raise g t low m⟩
    intro w yes
    obtain ⟨_,z,_,hit,_,_,k⟩ := (new.2 _ _ _ row b m).mp yes
    exact ⟨z,(sel.2 _ _ _ row b m).mpr hit,Mirror.raise g k low m⟩
  exact ⟨x,o,mirrorRefl g p a,by rw [← z]; exact zero_le _⟩

theorem lowerGrade (o : Tree p raw rank (S E) U x) :
    ∃ z, Tree p raw rank (S E) U z ∧ Mirror p raw rank (S E) x z ∧
      le (rank z) (allowance s E U) :=
  reduced g p _ E U x rfl o

#print axioms lowerGrade
end LTF.TOP3.Command.Heredity.Expiry
