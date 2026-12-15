import LTF.CHOICE.Scope
import LTF.CHOICE.TapeLevels

/-! Internal induction gives total rank levels and shows that every
set is contained in its level. Two levels are comparable even when
the presenting membership relation is externally ill-founded. -/
namespace LTF.CHOICE.Henkin.ZFData
open G Poset
variable {X : Type} {r : X → X → Prop}
variable {x y a b i j z t f g u v : X}

def Strict (r : X → X → Prop) (u v : X) := ∀ z, Sub r z u → r z v

def Ordered (r : X → X → Prop) (x y : X) :=
  ∀ u v, LevelAt r x u → LevelAt r y v →
    (Sub r u v ∨ Strict r v u) ∧ (Sub r v u ∨ Strict r u v)

theorem strictPure : Binary r (Strict r) := by
  intro Γ instScope u v hu hv
  unfold Strict
  apply TypedPure.all
  exact .imp (subPure .top (.wk hu)) (.mem .top (.wk hv))

theorem orderedPure : Binary r (Ordered r) := by
  intro Γ instScope x y hx hy
  unfold Ordered
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (levelPure (.wk (.wk hx)) (.wk .top))
  apply TypedPure.imp (levelPure (.wk (.wk hy)) .top)
  exact .both (.either (subPure (.wk .top) .top) (strictPure .top (.wk .top)))
    (.either (subPure .top (.wk .top)) (strictPure (.wk .top) .top))

variable (D : ZFData r)
include D

theorem levelled (x : X) : Levelled r x := by
  apply D.induct levelledPure
  intro a prev
  by_cases ready : Levelled r a
  · exact ready
  obtain ⟨f,h,reads,put⟩ := D.history a
  obtain ⟨u,law⟩ := D.gather a prev
  obtain ⟨g,new,split⟩ := D.append f a u
  have same : ∀ b, Levelled r b → ∀ z, Reads r g b z ↔ Reads r f b z := by
    intro b l z
    rw [split]
    refine ⟨fun p => p.resolve_right ?_,Or.inl⟩
    rintro ⟨rfl,_⟩
    exact ready l
  refine ⟨u,g,?_,new⟩
  intro b z m
  rcases (split _ _).mp m with old | ⟨rfl,rfl⟩
  · have bz := reads b z old
    obtain ⟨total,test⟩ := h b z old
    constructor
    · intro i k
      obtain ⟨v,t⟩ := total i k
      exact ⟨v,(same i (below bz k) v).mpr t⟩
    intro y
    rw [test]
    exact exists_congr fun i => exists_congr fun v => and_congr_right fun k =>
      and_congr (same i (below bz k) v).symm Iff.rfl
  constructor
  · intro i k
    obtain ⟨v,t⟩ := prev i k
    exact ⟨v,(split _ _).mpr (.inl (put _ k _ t))⟩
  intro y
  rw [law]
  constructor
  · rintro ⟨i,v,k,l,d⟩
    exact ⟨i,v,k,(split _ _).mpr (.inl (put _ k _ l)),d⟩
  rintro ⟨i,v,k,l,d⟩
  exact ⟨i,v,k,reads _ _ ((same _ (prev _ k) _).mp l),d⟩

theorem contained (h : LevelAt r x u) : Sub r x u := by
  let P := fun a => ∀ v, LevelAt r a v → Sub r a v
  have dp : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    exact .imp (levelPure (.wk .root) .top) (subPure (.wk .root) .top)
  suffices P x from this _ h
  apply D.induct dp
  intro a ih v d i m
  obtain ⟨b,l⟩ := below d m
  exact (D.member d i).mpr ⟨i,b,m,l,ih i m b l⟩

theorem side (l : LevelAt r x u) (v : X)
    (prev : ∀ a, r a x → ∀ b, LevelAt r a b → Sub r v b ∨ Strict r b v) :
    Sub r u v ∨ Strict r v u := by
  by_cases h : Sub r u v
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro bad
  apply h
  intro z hz
  obtain ⟨a,b,ma,g,t⟩ := (D.member l z).mp hz
  rcases prev a ma b g with sub | strict
  · apply False.elim
    apply bad
    intro i hi
    exact (D.member l i).mpr ⟨a,b,ma,g,fun j h => sub j (hi j h)⟩
  exact strict z t

theorem ordered (x y : X) : Ordered r x y := by
  let P := fun a => ∀ b, Ordered r a b
  have d : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    exact orderedPure (.wk .root) .top
  suffices P x from this y
  apply D.induct d
  intro a ih b
  apply D.induct (P := Ordered r a) (orderedPure (.param a) .root)
  intro c jh u v l m
  constructor
  · exact D.side l v (fun i h t k => (ih i h c t v k m).2)
  exact D.side m u (fun i h t k => (jh i h u t l k).1)

theorem less (l : LevelAt r x u) (m : LevelAt r y v) (bad : ¬ Sub r v u) : r u v :=
  ((D.ordered x y u v l m).2.resolve_left bad) u (fun _ h => h)

#print axioms levelled
#print axioms ordered
end LTF.CHOICE.Henkin.ZFData
