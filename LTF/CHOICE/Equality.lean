import LTF.CHOICE.Scope
import LTF.CHOICE.CompareNames

/-! The largest internally witnessed relation is stable under dense
strengthening. Its composition with its converse is again a bisimulation. -/
namespace LTF.CHOICE.Poset
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {p q x y z : X}

theorem reflexive (rows : Rows r) (sep : CutsFor r) (hp : r p P.base) (x : X) :
    P.Equates p x x := by
  let R := fun (_ a b : X) => a = b
  have pureR : Formula₃ r R := by
    intro Γ instScope i a b _ ha hb
    exact .eq ha hb
  have post : ∀ u a b, r u P.base → R u a b → P.Bisim R u a b := by
    intro u a b _ e
    change a = b at e
    subst b
    have m : P.Match R u a a := fun v l t h =>
      ⟨v,t,⟨l.1,P.refl _ l.1⟩,h,rfl⟩
    exact ⟨m,m⟩
  exact coinduct rows sep pureR post hp rfl

theorem Equates.symm (rows : Rows r) (sep : CutsFor r) (hp : r p P.base)
    (e : P.Equates p x y) : P.Equates p y x := by
  let R := fun u a b => P.Equates u a b ∨ P.Equates u b a
  have d : Formula₃ r R := by
    intro Γ instScope i a b hi ha hb
    exact .either (P.pureEquates hi ha hb) (P.pureEquates hi hb ha)
  have one {u a b} (v : P.Equates u a b) : P.Match R u a b :=
    v.matches.1.map (fun _ _ _ _ h => .inl h)
  have two {u a b} (v : P.Equates u a b) : P.Match R u b a :=
    v.matches.2.map (fun _ _ _ _ h => .inl h)
  refine coinduct rows sep d ?_ hp (Or.inr e)
  intro u a b _ h
  rcases h with v|v
  · exact ⟨one v,two v⟩
  exact ⟨two v,one v⟩

theorem Equates.weaken (rows : Rows r) (sep : CutsFor r) (hp : r p P.base)
    (e : P.Equates p x y) (b : P.Below q p) : P.Equates q x y := by
  let R := fun u a v => ∃ t, r t P.base ∧ P.Below u t ∧ P.Equates t a v
  have d : Formula₃ r R := by
    intro Γ instScope i a v hi ha hv
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param P.base))
      (.both (P.pureBelow (.wk hi) .top) (P.pureEquates .top (.wk ha) (.wk hv)))
  have inc : ∀ t a v, r t P.base → P.Equates t a v → R t a v :=
    fun t _ _ h k => ⟨t,h,⟨h,P.refl _ h⟩,k⟩
  refine coinduct rows sep d ?_ b.1 ⟨p,hp,b,e⟩
  rintro u a v _ ⟨t,h,l,k⟩
  obtain ⟨m,n⟩ := k.matches
  exact ⟨fun _ w => m.map inc _ (w.trans l h),fun _ w => n.map inc _ (w.trans l h)⟩

private def Joint (P : Poset r) (u a b : X) :=
  ∃ t, P.Equates u a t ∧ P.Equates u b t

private theorem compareJoint (rows : Rows r) (sep : CutsFor r)
    (hp : r p P.base) (l : P.Equates p x z) (m : P.Equates p y z) : P.Match P.Joint p x y := by
  intro t i a e
  obtain ⟨u,b,k,c,d⟩ := l.matches.1 _ i _ e
  obtain ⟨v,f,w,g,h⟩ := m.matches.2 u (k.trans i hp) b c
  exact ⟨v,f,w.trans k i.1,g,b,d.weaken rows sep k.1 w,h.symm rows sep w.1⟩

theorem Equates.trans (rows : Rows r) (sep : CutsFor r) (hp : r p P.base)
    (l : P.Equates p x y) (m : P.Equates p y z) : P.Equates p x z := by
  have d : Formula₃ r P.Joint := by
    intro Γ instScope i a b hi ha hb
    unfold Joint
    apply TypedPure.ex
    exact .both (P.pureEquates (.wk hi) (.wk ha) .top)
      (P.pureEquates (.wk hi) (.wk hb) .top)
  refine coinduct rows sep d ?_ hp ⟨y,l,m.symm rows sep hp⟩
  rintro u a b h ⟨t,i,j⟩
  exact ⟨compareJoint rows sep h i j,compareJoint rows sep h j i⟩

#print axioms Equates.trans
end LTF.CHOICE.Poset
