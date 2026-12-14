import LTF.TOP3.StackOrder

/-! All legal addresses through any one internal depth have
one common internal strict bound. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

theorem short (a : Live K i x) (b : Live K i y) (d : Walk i n x y) :
    le n K := ((laws K i).2.2.2.1 _ _ _ a b d).2

theorem bound (K i : M) :
    ∃ b, ∀ j, le j i → ∀ x, Live K j x → lt x b := by
  let P := fun i : M => ∃ b, ∀ j, le j i → ∀ x, Live K j x → lt x b
  have d := liveDef K
  have dp : Definable P := by
    unfold P le
    definable
  apply induction_on i dp
  · refine ⟨S K,?_⟩
    intro j l x a
    rcases l with bad|rfl
    · exact (not_lt_zero j bad).elim
    exact lt_succ.mpr (liveZero.mp a)
  rintro n ⟨b,g⟩
  refine ⟨add b (pair b (S K)),?_⟩
  intro j h x a
  rcases h with l|rfl
  · exact lt_of_lt_of_le (g _ (lt_succ.mp l) x a) (le_add_right ..)
  obtain ⟨y,k,z,rfl,u,v,e⟩ := liveStep.mp a
  have t := pair_lt_pair (g _ (le_refl _) _ u) (lt_succ.mpr (short u v e))
  exact lt_of_lt_of_le t (le_add_left ..)

theorem roomNext (a : Live K i x) :
    (∃ y, Live K i y ∧ Walk i (reserve n g) x y) ↔
      Live K (S i) (pair x g) ∧ ∃ z, Live K (S i) z ∧ Walk (S i) n (pair x g) z := by
  constructor
  · rintro ⟨y,b,e⟩
    obtain ⟨z,c,l,r⟩ := stepSplit (n := ticks n g) (m := advance n g) (laws K i) a b e
    have room := cut (n := g) (laws K i) a b e
      (le_trans (le_add_right ..) (le_add_left ..))
    exact ⟨livePair.mpr ⟨a,room⟩,pair z (advance n g),
      livePair.mpr ⟨c,y,b,r⟩,walkStep.mpr ⟨rfl,l⟩⟩
  rintro ⟨_,z,c,e⟩
  obtain ⟨v,u,y,rfl,d,b,r⟩ := liveStep.mp c
  obtain ⟨rfl,l⟩ := walkStep.mp e
  exact ⟨y,b,stepJoin (laws K i) a d b l r⟩

theorem oneLive : Live K (num 1) (pair x g) ↔ le x K ∧ le g x := by
  rw [numeral 0,livePair]
  simp only [liveZero,walkZero]
  constructor
  · rintro ⟨a,y,_,rfl⟩
    exact ⟨a,le_add_right ..⟩
  rintro ⟨a,b⟩
  obtain ⟨y,k⟩ := (roomBottom (⟨x,a⟩ : Counter K)).mpr b
  exact ⟨a,y.val,y.property,k⟩

#print axioms bound
#print axioms roomNext
end LTF.TOP3.Command.Age.Stack
