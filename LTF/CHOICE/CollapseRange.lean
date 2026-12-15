import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseColumn

/-! Least representatives in a collapsed column.  The graph of
appearances is a relation in the extension, so both the injection
and the resulting order are themselves sets there. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r A : X → X → Prop} {d K f : X}

theorem firstAppearance (S : Sets r) (ord : Ordinal r d) (dp : Formula r A)
    (one : ∀ i x y, A i x → A i y → x = y)
    (onto : ∀ x, r x K → ∃ i, r i d ∧ A i x) :
    ∃ f, Injects r f K d := by
  let R := fun x i => A i x
  have dr : Formula r R := by
    intro Γ instScope u v hu hv
    exact dp hv hu
  have total : ∀ x, r x K → ∃ i, r i d ∧ First r R x i := by
    intro x mx
    exact S.least (P := R x) (dr (.param x) .root) ord.1 (onto x mx)
  have uniq : ∀ x, r x K → ∀ i j, r i d → r j d → First r R x i → First r R x j → i = j := by
    intro x _ i j mi mj a b
    rcases ord.2.2 i j mi mj with e|l|l
    · exact e
    · exact (b.2 i l a.1).elim
    exact (a.2 j l b.1).elim
  obtain ⟨f,m,read⟩ := S.collect (firstFormula dr) total uniq
  exact ⟨f,m,fun x y i e h =>
    one i x y ((read x i).mp e).2.2.1 ((read y i).mp h).2.2.1⟩

def Earlier (r : X → X → Prop) (f x y : X) :=
  ∃ i j, Reads r f x i ∧ Reads r f y j ∧ r i j

theorem earlierFormula (r : X → X → Prop) (f : X) : Formula r (Earlier r f) := by
  intro Γ instScope x y hx hy
  unfold Earlier
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk (.wk hx)) (.wk .top))
    (.both (TypedPure.reads (.param f) (.wk (.wk hy)) .top) (.mem (.wk .top) .top))

theorem Injects.ordered (e : Injects r f K d) (S : Sets r) (ord : Ordinal r d) :
    ∃ W, WellOrdered r K W := by
  obtain ⟨W,_,read⟩ := S.pack (earlierFormula r f) K K
  refine ⟨W,⟨?_,?_⟩⟩
  · intro x y mx my
    obtain ⟨i,rx,_⟩ := e.1.2.1 x mx
    obtain ⟨j,ry,_⟩ := e.1.2.1 y my
    rcases ord.2.2 i j (e.1.2.2 x i rx) (e.1.2.2 y j ry) with eq|l|l
    · subst j
      exact .inl (e.2 x y i rx ry)
    · exact .inr (.inl ((read x y).mpr ⟨mx,my,i,j,rx,ry,l⟩))
    exact .inr (.inr ((read y x).mpr ⟨my,mx,j,i,ry,rx,l⟩))
  intro s sub ne
  have dp : TypedPure r id (fun i => ∃ x, r x s ∧ Reads r f x i) := by
    apply TypedPure.ex
    exact .both (.mem .top (.param s)) (TypedPure.reads (.param f) .top (.wk .root))
  obtain ⟨x,mx⟩ := ne
  obtain ⟨i,rx,_⟩ := e.1.2.1 x (sub x mx)
  obtain ⟨j,_,⟨y,my,ry⟩,first⟩ := S.least dp ord.1 ⟨i,e.1.2.2 x i rx,x,mx,rx⟩
  refine ⟨y,my,?_⟩
  intro z mz edge
  obtain ⟨_,_,k,l,rk,rl,lt⟩ := (read z y).mp edge
  rw [single e.1 rl ry] at lt
  exact first k lt ⟨z,mz,rk⟩

def Appears (r : X → X → Prop) (G j i y : X) :=
  ∃ k, OP r i j k ∧ Reads r G k y

theorem columnOrder (S : Sets r) (ord : Ordinal r d) {G j : X}
    (functional : Compatible r G G)
    (hits : ∀ y, r y K → ∃ i, r i d ∧ Appears r G j i y) :
    ∃ W, WellOrdered r K W := by
  have dp : Formula r (Appears r G j) := by
    intro Γ instScope i y hi hy
    unfold Appears
    apply TypedPure.ex
    exact .both (TypedPure.op (.wk hi) (.param j) .top) (TypedPure.reads (.param G) .top (.wk hy))
  have one : ∀ i x y, Appears r G j i x → Appears r G j i y → x = y := by
    rintro i x y ⟨k,op,rx⟩ ⟨l,q,ry⟩
    rw [S.pairEq q op] at ry
    exact functional k x y rx ry
  obtain ⟨_,inj⟩ := firstAppearance S ord dp one hits
  exact inj.ordered S ord

#print axioms columnOrder
end LTF.CHOICE.Collapse
