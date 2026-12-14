import LTF.TOP3.StackReplay

/-! A view with both levels named explicitly. These are the
links used by rows whose two subformulas have different ranks. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def Link (i j x y : M) := ∃ n, j = add i n ∧ View n x y

theorem linkDef : Definable₄ (Link (M := M)) := by
  unfold Definable₄ Link
  apply dp_ex
  exact dp_and (dp_eq (dt_var 2) (dt_add (dt_var 1) (dt_var 0)))
    (dpView (dt_var 0) (dt_var 3) (dt_var 4))

theorem fixed : Link i i x y ↔ x = y := by
  constructor
  · rintro ⟨n,q,h⟩
    have l := add_left_cancel ((add_zero i).trans q)
    rwa [← l,viewZero] at h
  rintro rfl
  exact ⟨_,(add_zero _).symm,viewZero.mpr rfl⟩

theorem linkNext : Link i (S j) (pair x g) y ↔
    (i = S j ∧ pair x g = y) ∨ Link i j x y := by
  constructor
  · rintro ⟨n,f,h⟩
    rcases zero_or_succ n with rfl|⟨m,rfl⟩
    · rw [add_zero] at f
      exact .inl ⟨f.symm,viewZero.mp h⟩
    rw [add_succ] at f
    exact .inr ⟨_,succ_inj f,viewNext.mp h⟩
  rintro (⟨rfl,rfl⟩|⟨n,f,h⟩)
  · exact fixed.mpr rfl
  exact ⟨S n,by rw [f,add_succ],viewNext.mpr h⟩

theorem link (q : le i j) (a : Live K j x) : ∃ y, Link i j x y := by
  rcases q with h|rfl
  · obtain ⟨n,rfl⟩ := lt_iff_add.mp h
    obtain ⟨y,v,_⟩ := view (S n) a
    exact ⟨_,_,rfl,v⟩
  exact ⟨_,fixed.mpr rfl⟩

theorem Link.live (t : Link i j x y) (a : Live K j x) : Live K i y := by
  obtain ⟨n,rfl,v⟩ := t
  exact viewLive a v

theorem Link.unique (t : Link i j x y) (a : Live K j x) (u : Link i j x z) : y = z := by
  obtain ⟨n,rfl,v⟩ := t
  obtain ⟨m,e,w⟩ := u
  have eq : n = m := add_left_cancel e
  subst m
  obtain ⟨b,_,_,f⟩ := view n a
  exact (f y v).trans (f z w).symm

theorem Link.push (p : Link i j x u) (q : Link i j y v)
    (a : Live K j x) (b : Live K j y) (r : Push j x y) : Push i u v := by
  obtain ⟨n,rfl,f⟩ := p
  obtain ⟨m,e,g⟩ := q
  have eq : n = m := add_left_cancel e
  subst m
  exact preserves K i _ _ _ _ _ a b f g r

theorem Link.join (a : Link i j y z) (b : Link j k x y) : Link i k x z := by
  obtain ⟨n,rfl,l⟩ := b
  let D := fun n : M => ∀ x, View n x y → Link i (add j n) x z
  have d : Definable D := by
    unfold Definable D
    repeat' first
      | apply dpView
      | apply app₄ linkDef
      | apply dp_all
      | apply dp_imp
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices D n from this x l
  apply induction_on n d
  · intro x f
    rw [add_zero,viewZero.mp f]
    exact a
  intro r ih b f
  obtain ⟨u,v,h,_,w,c,g,rfl,e⟩ := more.mp f
  obtain ⟨p,q⟩ := pair_inj e
  rw [add_succ,p]
  exact linkNext.mpr (.inr (ih w (by rw [q]; exact h)))

#print axioms Link.join
end LTF.TOP3.Command.Age.Stack
