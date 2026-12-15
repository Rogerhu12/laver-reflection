import LTF.CHOICE.Scope
import LTF.CHOICE.Equality

/-! If no condition equates the two names, it is dense to have a
particular entry which will witness the difference. -/
namespace LTF.CHOICE.Poset
open G Lift
variable {X : Type} {r : X → X → Prop} {P : Poset r} {p x y : X}

theorem equatesOfBisim (rows : Rows r) (sep : CutsFor r)
    (hp : r p P.base) (e : P.Bisim P.Equates p x y) : P.Equates p x y := by
  let R := fun u a b => P.Equates u a b ∨ (u = p ∧ a = x ∧ b = y)
  have d : Formula₃ r R := by
    intro Γ instScope i a b hi ha hb
    exact .either (P.pureEquates hi ha hb)
      (.both (.eq hi (.param p)) (.both (.eq ha (.param x)) (.eq hb (.param y))))
  refine coinduct rows sep d ?_ hp (.inr ⟨rfl,rfl,rfl⟩)
  intro u a b _ h
  have v : P.Bisim P.Equates u a b := by
    rcases h with m|⟨rfl,rfl,rfl⟩
    · exact m.matches
    exact e
  exact ⟨v.1.map (fun _ _ _ _ k => .inl k),v.2.map (fun _ _ _ _ k => .inl k)⟩

theorem equatesIff (rows : Rows r) (sep : CutsFor r) (hp : r p P.base) :
    P.Equates p x y ↔ P.Bisim P.Equates p x y :=
  ⟨Equates.matches,equatesOfBisim rows sep hp⟩

def Missing (P : Poset r) (p x y : X) :=
  ∃ a, P.Active x p a ∧
    ∀ u b, P.Below u p → P.Active y u b → ¬ P.Equates u a b

def Decision (P : Poset r) (p x y : X) :=
  P.Equates p x y ∨ P.Missing p x y ∨ P.Missing p y x

theorem pureMissing (P : Poset r) : Formula₃ r P.Missing := by
  intro Γ instScope i a b hi ha hb
  unfold Missing
  apply TypedPure.ex
  apply TypedPure.both (P.pureActive (.wk ha) (.wk hi) .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (P.pureBelow (.wk .top) (.wk (.wk (.wk hi))))
    (.imp (P.pureActive (.wk (.wk (.wk hb))) (.wk .top) .top)
      (.neg (P.pureEquates (.wk .top) (.wk (.wk .top)) .top)))

theorem pureDecision (P : Poset r) (x y : X) :
    TypedPure r id (fun u => P.Decision u x y) :=
  .either (P.pureEquates .root (.param x) (.param y))
    (.either (P.pureMissing .root (.param x) (.param y))
      (P.pureMissing .root (.param y) (.param x)))

theorem matchOrMissing (P : Poset r) (p x y : X) :
    P.Match P.Equates p x y ∨ ∃ q, P.Below q p ∧ P.Missing q x y := by
  by_cases v : ∃ q, P.Below q p ∧ P.Missing q x y
  · exact .inr v
  left
  intro q l a h
  apply Classical.byContradiction
  intro no
  exact v ⟨q,l,a,h,fun u b e g k => no ⟨u,b,e,g,k⟩⟩

theorem decideDense (rows : Rows r) (sep : CutsFor r)
    (p : P.Cond) (x y : X) :
    P.order.DenseBelow p (fun q => P.Decision q.val x y) := by
  intro t _
  rcases P.matchOrMissing t.val x y with h|⟨q,l,e⟩
  · rcases P.matchOrMissing t.val y x with k|⟨q,l,e⟩
    · exact ⟨t,P.order.refl _,.inl (equatesOfBisim rows sep t.property ⟨h,k⟩)⟩
    exact ⟨⟨q,l.1⟩,l.2,.inr (.inr e)⟩
  exact ⟨⟨q,l.1⟩,l.2,.inr (.inl e)⟩

theorem Ground.decision (rows : Rows r) (sep : CutsFor r)
    {H : P.Cond → Prop} (g : P.Ground H) (x y : X) :
    ∃ q, H q ∧ P.Decision q.val x y := by
  obtain ⟨p,hp⟩ := g.inhabited
  exact g.meets (sep _ (P.pureDecision x y)) hp (decideDense rows sep p x y)

#print axioms Ground.decision
end LTF.CHOICE.Poset
