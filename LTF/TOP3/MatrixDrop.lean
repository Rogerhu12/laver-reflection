import LTF.TOP3.MatrixFurther
import LTF.TOP3.MatrixIndex

/-! The first guard bounds every subsequent challenge from below.
The inner comparison index decreases strictly at each nonempty step. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


variable {w z : StateAt L P K j} {g : M}

theorem gateLow (h : Gate K (num 0) (pair k g) i) : le g i := by
  obtain ⟨_,_,y,_,e⟩ := gatePair.mp h
  rw [Stack.walkZero.mp e]
  exact le_add_right ..

theorem gateRange (a : Live K (S (num 0)) (pair k g)) :
    Gate K (num 0) (pair k g) i ↔ le g i ∧ le i k := by
  constructor
  · intro h
    exact ⟨gateLow h,Stack.pushZero.mp (gatePair.mp h).2.1⟩
  rintro ⟨l,u⟩
  have m := le_trans u (Stack.liveZero.mp (Stack.livePair.mp a).1)
  refine gatePair.mpr ⟨Stack.liveZero.mpr m,Stack.pushZero.mpr u,?_⟩
  rcases l with h|rfl
  · obtain ⟨n,e⟩ := lt_iff_add.mp h
    have b := m
    rw [e] at b
    exact ⟨_,Stack.liveZero.mpr (le_trans (le_add_left ..) b),Stack.walkZero.mpr e⟩
  exact ⟨num 0,Stack.liveZero.mpr (zero_le _),Stack.walkZero.mpr (add_zero _).symm⟩

theorem floor (w : StateAt L P K (S j)) :
    ∃ t k, Link (S (num 0)) (S j) w.2.val t ∧ Gate K (num 0) t k ∧
      ∀ z, Further R w z → ∀ t' k', Link (S (num 0)) (S j) z.2.val t' →
        Gate K (num 0) t' k' → le k k' := by
  obtain ⟨t,u⟩ := Stack.link (succ_le_of_lt (zero_lt_succ _)) w.2.property
  have a := u.live w.2.property
  obtain ⟨k,g,y,rfl,b,_,e⟩ := Stack.liveStep.mp a
  have q := le_add_right g y
  rw [← Stack.walkZero.mp e] at q
  refine ⟨_,g,u,(gateRange a).mpr ⟨le_refl _,q⟩,?_⟩
  intro z h t' k' link gate
  exact gateLow (gateBefore a (link.live z.2.property)
    (u.push link w.2.property z.2.property h.1) gate)

theorem Index.lower (q : Index w k) (r : Index z m) (h : Further R w z) : le m k :=
  Stack.pushZero.mp (q.push r w.2.property z.2.property h.1)

theorem dropView (u : Live K j x) (v : Live K j y) (a : Link i j x k) (b : Link i j y m)
    (h : Stack.Walk j (S n) x y) : ∃ r, Stack.Walk i (S r) k m := by
  obtain ⟨z,rfl,f⟩ := a
  obtain ⟨d,t,l⟩ := b
  have eq : z = d := add_left_cancel t
  subst d
  obtain ⟨r,s,_⟩ := Stack.projects K i z x y k m n u v f l h
  exact ⟨_,s⟩

theorem Index.drop (q : Index w k) (r : Index z m)
    (h : (Space L P K j).Step (S n) w z) : lt m k := by
  obtain ⟨a,b⟩ := dropView w.2.property z.2.property q r (n := n) h.2
  rw [Stack.walkZero.mp b,add_comm]
  exact lt_add_of_pos_right _ (zero_lt_succ _)

#print axioms floor
#print axioms Index.drop
end LTF.TOP3.Command.Age.Matrix
