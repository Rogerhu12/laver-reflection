import LTF.TOP3.Command

/-! One additional coordinate in an auxiliary order. The clock of a
point records an available length in the preceding order. All lengths
and the doubling law are internal to the PA model. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
variable {M W : Type} [Ops M] [IsPA M]

private theorem existsTicks (n g : M) :
    ∃ t, S (add g t) = mul (S g) (pow (num 2) n) := by
  rcases le_mul_of_pos_right (S g) (two_pow_pos n) with h|h
  · obtain ⟨t,e⟩ := lt_iff_add.mp h
    exact ⟨S t,by rw [← succ_add,e]⟩
  exact ⟨num 0,by rw [add_zero]; exact h⟩

noncomputable def ticks (n g : M) := Classical.choose (existsTicks n g)
noncomputable def advance (n g : M) := add g (ticks n g)

theorem clock (n g : M) :
    S (advance n g) = mul (S g) (pow (num 2) n) :=
  Classical.choose_spec (existsTicks n g)

theorem clockZero (g : M) : advance (num 0) g = g := by
  apply succ_inj
  rw [clock,pow_zero,mul_one]

theorem ticksZero (g : M) : ticks (num 0) g = num 0 :=
  add_left_cancel ((clockZero g).trans (add_zero g).symm)

theorem clockSum (n m g : M) :
    advance (add n m) g = advance m (advance n g) := by
  apply succ_inj
  rw [clock,clock,clock,pow_add,mul_assoc]

theorem ticksSum (n m g : M) :
    ticks (add n m) g = add (ticks n g) (ticks m (advance n g)) := by
  apply add_left_cancel (a := g)
  rw [← add_assoc]
  exact clockSum n m g

theorem clockSucc (n g : M) :
    advance (S n) g = S (add (advance n g) (advance n g)) := by
  apply succ_inj
  rw [clock,pow_succ,← mul_assoc,mul_two,← clock,succ_add,add_succ]

noncomputable def reserve (n g : M) := add (ticks n g) (advance n g)

theorem ticksSucc (n g : M) :
    ticks (S n) g = S (reserve n g) := by
  apply add_left_cancel (a := g)
  change advance (S n) g = add g (S (add (ticks n g) (advance n g)))
  rw [clockSucc,add_succ,← add_assoc] <;> rfl

theorem enough (n g : M) : le (reserve n g) (advance (S n) g) := by
  rw [clockSucc]
  exact le_trans (add_le_add_right (le_add_left g (ticks n g)) (advance n g))
    (le_of_lt (lt_succ_self _))

variable {F : Frame M W} {n m : M}
def Room (F : Frame M W) (k : M) (x : W) := ∃ y, F.Step k x y

theorem Room.smaller {x : W} (a : Room F n x) (u : le m n) : Room F m x := by
  obtain ⟨y,t⟩ := a
  obtain ⟨z,p,_⟩ := Frame.cut t u
  exact ⟨z,p⟩

structure State (F : Frame M W) where
  base : W
  bound : M
  ready : Room F bound base

def Next (n : M) (w z : State F) :=
  z.bound = advance n w.bound ∧ F.Step (ticks n w.bound) w.base z.base

def Push (w z : State F) :=
  F.Move w.base z.base ∧ le w.bound z.bound

structure Order (F : Frame M W) : Prop where
  join : ∀ {n m x y z}, F.Step n x y → F.Step m y z → F.Step (add n m) x z
  comp : ∀ {x y z}, F.Move x y → F.Move y z → F.Move x z
  walk : ∀ {n x y}, F.Step n x y → F.Move x y

def extend (f : Order F) : Frame M (State F) where
  Step := Next
  Move := Push
  refl w := ⟨(clockZero w.bound).symm,by rw [ticksZero]; exact F.refl _⟩
  split := by
    intro n m w z h
    obtain ⟨b,p⟩ := h
    rw [clockSum] at b
    rw [ticksSum] at p
    obtain ⟨u,a,c⟩ := F.split p
    have valid : Room F (advance n w.bound) u := by
      have live := z.ready
      rw [b] at live
      obtain ⟨y,d⟩ := live
      have q : le (advance n w.bound) (advance m (advance n w.bound)) :=
        le_add_right ..
      exact Room.smaller (F := F) (n := add (ticks m (advance n w.bound))
        (advance m (advance n w.bound))) ⟨y,f.join c d⟩ (le_trans q (le_add_left ..))
    exact ⟨⟨u,advance n w.bound,valid⟩,⟨rfl,a⟩,⟨b,c⟩⟩

variable (f : Order F)

theorem order : Order (extend f) where
  join := by
    intro n m x y z h k
    obtain ⟨a,b⟩ := h
    obtain ⟨c,d⟩ := k
    rw [a] at c d
    change Next (add n m) x z
    rw [Next,ticksSum,clockSum]
    exact ⟨c,f.join b d⟩
  comp := fun p q => ⟨f.comp p.1 q.1,le_trans p.2 q.2⟩
  walk := by
    intro n x y p
    obtain ⟨a,b⟩ := p
    exact ⟨f.walk b,by rw [a]; exact le_add_right ..⟩

theorem replay {w : State F} {x : W} (moved : F.Move w.base x)
    (room : Room F (reserve n w.bound) x) :
    ∃ y z, Push w y ∧ Next n y z ∧ y.base = x := by
  obtain ⟨t,path⟩ := room
  obtain ⟨u,left,right⟩ := F.split (n := ticks n w.bound) (m := advance n w.bound) path
  have valid : Room F w.bound x :=
    Room.smaller (F := F) (n := reserve n w.bound) ⟨t,path⟩
      (le_trans (le_add_right w.bound (ticks n w.bound))
        (le_add_left (ticks n w.bound) (advance n w.bound)))
  exact ⟨⟨x,w.bound,valid⟩,⟨u,advance n w.bound,t,right⟩,⟨moved,le_refl _⟩,⟨rfl,left⟩,rfl⟩

def lift (A : Test F) : Test (extend f) where
  holds w := A w.base
  stable t := A.stable t.2
  cov t := A.cov t.1

def deny (A : Test F) : Test (extend f) where
  holds w := ∀ x, F.Move w.base x → Room F w.bound x → ¬ A x
  stable := by
    intro n w z e h x p r
    have q : le w.bound z.bound := ((order f).walk e).2
    exact h x (f.comp (f.walk e.2) p) (r.smaller q)
  cov := fun t h x p r => h x (f.comp t.1 p) (r.smaller t.2)

theorem reject (A : Test F) : Reject (lift f A) (deny f A) where
  clash := fun {w} yes no => no w.base (f.walk (F.refl w.base)) w.ready yes
  abstracted := by
    intro P n close w z e yes x r t a
    obtain ⟨g,k⟩ := e
    rw [g] at t
    obtain ⟨y,u,p,b,d⟩ := replay (n := n) (w := w)
      (f.comp (f.walk k) r) (t.smaller (enough ..))
    exact close b ⟨P.cov p yes,show A y.base from d.symm ▸ a⟩

theorem keep {A B : Test F} (r : Reject A B) :
    Reject (lift f A) (lift f B) where
  clash := fun h k => r.clash h k
  abstracted := by
    intro P n close w z e yes
    let U : Test F := ⟨F.Move w.base,fun t g => f.comp g (f.walk t),fun t g => f.comp g t⟩
    have c : Closes (reserve n w.bound) (U.both A) := by
      intro x v m h
      obtain ⟨y,u,p,b,d⟩ := replay (n := n) (w := w) (x := x) h.1 ⟨v,m⟩
      exact close b ⟨P.cov p yes,show A y.base from d.symm ▸ h.2⟩
    have p : F.Step (ticks (S n) w.bound) w.base z.base := e.2
    rw [ticksSucc] at p
    exact r.abstracted c p (f.walk (F.refl w.base))

#print axioms ticksSucc
#print axioms reject
#print axioms keep
end LTF.TOP3.Command.Age
