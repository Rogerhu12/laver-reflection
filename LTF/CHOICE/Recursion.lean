import LTF.CHOICE.Scope
import LTF.CHOICE.RecursionRule

/-! Collect previous histories, take their union, and append the one
remaining value if it was not already computed in an earlier history. -/
namespace LTF.CHOICE.Recursion
open G Poset
variable {X : Type} {r : X → X → Prop} {F : X → X → X → Prop} {x f y : X}

def Reaches (r : X → X → Prop) (F : X → X → X → Prop) (x f : X) :=
  History r F f ∧ ∃ y, Reads r f x y

theorem reachesPure (L : Rule r F) : Binary r (Reaches r F) := by
  intro Γ instScope a b ha hb
  unfold Reaches
  apply TypedPure.both (historyPure L hb)
  apply TypedPure.ex
  exact TypedPure.reads (.wk hb) (.wk ha) .top

theorem merge (B : Base r) (L : Rule r F)
    (prev : ∀ a, r a x → ∃ b, Computes r F a b) :
    ∃ u, History r F u ∧ TotalAt r u x := by
  obtain ⟨t,k⟩ := B.collect _ (reachesPure L) x
  obtain ⟨s,m⟩ := B.sep _ (historyPure L .root) t
  obtain ⟨u,v⟩ := B.union s
  have inc {g} (p : r g s) (a b : X) (e : Reads r g a b) : Reads r u a b := by
    obtain ⟨j,l,h⟩ := e
    exact ⟨j,(v j).mpr ⟨g,p,l⟩,h⟩
  have back {a b} (e : Reads r u a b) : ∃ g, r g s ∧ Reads r g a b := by
    obtain ⟨j,l,h⟩ := e
    obtain ⟨g,p,i⟩ := (v j).mp l
    exact ⟨g,p,j,i,h⟩
  refine ⟨u,?_,?_⟩
  · intro a b e
    obtain ⟨g,p,i⟩ := back e
    have h := ((m g).mp p).2
    obtain ⟨l,j⟩ := h _ _ i
    constructor
    · intro z q
      obtain ⟨w,d⟩ := l _ q
      exact ⟨w,inc p _ _ d⟩
    refine L.localEq (sync B L h l (inc p) ?_) j
    intro z _ w d
    obtain ⟨g',p',i'⟩ := back d
    exact ⟨g',((m _).mp p').2,i'⟩
  intro a ha
  obtain ⟨b,g,h,i⟩ := prev _ ha
  obtain ⟨g',p,j,w,e⟩ := k a ha ⟨g,h,b,i⟩
  exact ⟨w,inc ((m g').mpr ⟨p,j⟩) _ _ e⟩

theorem extend (B : Base r) (L : Rule r F) (h : History r F f) (k : TotalAt r f x)
    (d : F x f y) : Computes r F x y := by
  by_cases old : ∃ z, Reads r f x z
  · obtain ⟨z,i⟩ := old
    rw [L.single d (h _ _ i).2]
    exact ⟨f,h,i⟩
  obtain ⟨p,o⟩ := B.rows.op x y
  obtain ⟨s,m⟩ := B.rows.two p p
  obtain ⟨g,j⟩ := B.rows.join f s
  have inc (a b : X) (e : Reads r f a b) : Reads r g a b := by
    obtain ⟨v,u,l⟩ := e
    exact ⟨v,(j _).mpr (.inl u),l⟩
  have back {a b} (e : Reads r g a b) : Reads r f a b ∨ (a = x ∧ b = y) := by
    obtain ⟨v,u,l⟩ := e
    rcases (j _).mp u with w|w
    · exact .inl ⟨v,w,l⟩
    have z := ((m _).mp w).elim id id
    subst v
    exact .inr (op_unique l o)
  have carry {a b} (u : TotalAt r f a) (v : F a f b) : TotalAt r g a ∧ F a g b := by
    constructor
    · intro c e
      obtain ⟨t,w⟩ := u c e
      exact ⟨t,inc _ _ w⟩
    refine L.localEq ?_ v
    intro c e t
    refine ⟨inc _ _,?_⟩
    intro w
    rcases back w with i|⟨rfl,_⟩
    · exact i
    exact (old (u _ e)).elim
  refine ⟨g,?_,p,(j _).mpr (.inr ((m _).mpr (.inl rfl))),o⟩
  intro a b v
  rcases back v with e|⟨rfl,rfl⟩
  · exact carry (h _ _ e).1 (h _ _ e).2
  exact carry k d

theorem recursion (B : Base r) (L : Rule r F) (x : X) : ∃ y, Computes r F x y := by
  let Q := fun x => ∃ y, Computes r F x y
  have d : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    exact computesPure L (.wk .root) .top
  refine B.induct d ?_ x
  intro a prev
  obtain ⟨f,h,k⟩ := merge B L prev
  obtain ⟨y,p⟩ := L.total a f k
  exact ⟨y,extend B L h k p⟩

#print axioms recursion
end LTF.CHOICE.Recursion
