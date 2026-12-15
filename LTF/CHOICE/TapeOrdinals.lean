import LTF.CHOICE.Scope
import LTF.CHOICE.Recursion
import LTF.TOP3.Critical

namespace LTF.CHOICE.Base
open G Poset
variable {X : Type} {r : X → X → Prop} (B : Base r)
variable {a b c i j x y z u v t V W f g : X}

theorem closedPure : Unary r (Closed r) := by
  intro Γ instScope a h
  unfold Closed
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk h))
  apply TypedPure.all
  exact .imp (.mem .top (.wk .top)) (.mem .top (.wk (.wk h)))

theorem ordinalPure : Unary r (Ordinal r) := by
  intro Γ instScope a h
  unfold Ordinal
  apply TypedPure.both (closedPure h)
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.wk h)) (closedPure .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.mem (.wk .top) (.wk (.wk h))) (.imp (.mem .top (.wk (.wk h)))
    (.either (.eq (.wk .top) .top)
      (.either (.mem (.wk .top) .top) (.mem .top (.wk .top)))))

theorem subPure : Binary r (Sub r) := by
  intro Γ instScope a b h k
  unfold G.Sub
  apply TypedPure.all
  exact .imp (.mem .top (.wk h)) (.mem .top (.wk k))

noncomputable def succ (x : X) := Classical.choose (TOP3.Critical.adjoin B.rows x x)

theorem next (x : X) : Next r x (B.succ x) :=
  Classical.choose_spec (TOP3.Critical.adjoin B.rows x x)

theorem step (x : X) : r x (B.succ x) := (B.next x x).mpr (.inr rfl)

theorem succOrd (h : Ordinal r a) : Ordinal r (B.succ a) := by
  constructor
  · intro x m y l
    apply (B.next _ _).mpr
    rcases (B.next _ _).mp m with k|rfl
    · exact .inl (h.1 x k y l)
    exact .inl l
  constructor
  · intro x m
    rcases (B.next _ _).mp m with k|rfl
    · exact h.2.1 _ k
    exact h.1
  intro x y m l
  rcases (B.next _ _).mp m with k|rfl <;> rcases (B.next _ _).mp l with t|rfl
  · exact h.2.2 x y k t
  · exact .inr (.inl k)
  · exact .inr (.inr t)
  exact .inl rfl

include B

theorem ir (x : X) : ¬ r x x := B.toSets.irrefl x

theorem asymm (h : r x y) : ¬ r y x := by
  intro e
  obtain ⟨s,t⟩ := B.rows.two x y
  have a := (t x).mpr (.inl rfl)
  have b := (t y).mpr (.inr rfl)
  obtain ⟨z,m,k⟩ := B.foundation s ⟨x,a⟩
  rcases (t z).mp m with rfl|rfl
  · exact k _ e b
  exact k _ h a

theorem gap (u : Ordinal r a) (v : Ordinal r b) (miss : ¬ Sub r a b) :
    ∃ x, r x a ∧ ¬ r x b ∧ ∀ i, r i x ↔ r i a ∧ r i b := by
  obtain ⟨s,h⟩ := B.sep (fun i => ¬ r i b) (.neg (.mem .root (.param _))) a
  have inhabited : ∃ i, r i s := by
    apply Classical.byContradiction
    intro no
    exact miss (fun i m => Classical.byContradiction (fun g => no ⟨i,(h i).mpr ⟨m,g⟩⟩))
  obtain ⟨x,m,l⟩ := B.foundation s inhabited
  obtain ⟨xa,xb⟩ := (h x).mp m
  refine ⟨x,xa,xb,?_⟩
  intro i
  constructor
  · intro g
    have e := u.1 x xa i g
    exact ⟨e,Classical.byContradiction (fun q => l i g ((h i).mpr ⟨e,q⟩))⟩
  rintro ⟨k,t⟩
  rcases u.2.2 i x k xa with e|e|e
  · exact (xb (e ▸ t)).elim
  · exact e
  exact (xb (v.1 i t x e)).elim

theorem compareOrd (u : Ordinal r a) (v : Ordinal r b) : a = b ∨ r a b ∨ r b a := by
  by_cases ab : Sub r a b
  · by_cases ba : Sub r b a
    · exact .inl (B.ext a b fun i => ⟨ab i,ba i⟩)
    obtain ⟨x,h,_,k⟩ := B.gap v u ba
    have e := B.ext x a fun i => (k i).trans ⟨And.right,fun h => ⟨ab i h,h⟩⟩
    exact .inr (.inl (e ▸ h))
  obtain ⟨x,h,m,k⟩ := B.gap u v ab
  by_cases ba : Sub r b a
  · have e := B.ext x b fun i => (k i).trans ⟨And.right,fun h => ⟨ba i h,h⟩⟩
    exact .inr (.inr (e ▸ h))
  obtain ⟨y,l,_,g⟩ := B.gap v u ba
  have e := B.ext x y fun i => (k i).trans (and_comm.trans (g i).symm)
  exact (m (e.symm ▸ l)).elim

theorem ordLe (u : Ordinal r a) (v : Ordinal r b) (h : Sub r a b) : a = b ∨ r a b :=
  (B.compareOrd u v).elim Or.inl (fun g => .inr (g.resolve_right (fun m => B.ir b (h b m))))

theorem succDef : Binary r (fun x y => B.succ x = y) := by
  intro Γ instScope x y hx hy
  have eq (x y : X) : B.succ x = y ↔ Next r x y :=
    ⟨fun e => e ▸ B.next x,fun h => B.ext _ _ (fun z => (B.next x z).trans (h z).symm)⟩
  simp only [eq,Next]
  apply TypedPure.all
  exact .iff' (.mem .top (.wk hy)) (.either (.mem .top (.wk hx)) (.eq .top (.wk hx)))

#print axioms compareOrd
end LTF.CHOICE.Base
