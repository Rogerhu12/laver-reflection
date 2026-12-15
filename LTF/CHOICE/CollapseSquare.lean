import LTF.CHOICE.CollapseSquareBound

/-! Recursing through b + 1 steps in height order must stop by b.
Otherwise the b-th pair bounds a square containing all earlier pairs. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Many (r : X → X → Prop) (b : X) :=
  ∀ v, r v b → ∃ a, (r a b ∨ a = b) ∧ r v a ∧ Regular r a

def Square (r : X → X → Prop) (a : X) :=
  ∃ K q, Product r a a K ∧ Injects r q K a

def PriorSquares (r : X → X → Prop) (b : X) :=
  ∀ v, r v b → ∀ f d K, Injects r f d K →
    (∀ i, r i b → ∃ p, Reads r f i p ∧ Inside r v p) → Square r b

theorem finish {T : X} (B : Base r) (lim : Limit r b)
    (prev : PriorSquares r b) (p : Product r b b K)
    (prio : ∀ x y, r x K → r y K → Before r b x y → Reads r W x y)
    (dom : ∀ x, r x K → Located r T x)
    (run : Follows r (Select r K W (Unused r T)) f)
    (m : MapsTo r f (B.succ b) K) : Square r b := by
  have inj := unusedInjects B.rows (B.succOrd lim.1) m run
  obtain ⟨x,e,_⟩ := m.2.1 b (B.step b)
  have mx := m.2.2 _ _ e
  obtain ⟨v,mv,h⟩ := insideSome lim p mx
  apply prev v mv _ _ _ inj
  intro i l
  obtain ⟨y,q,_⟩ := m.2.1 i ((B.next b i).mpr (.inl l))
  refine ⟨y,q,?_⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨w,g,z⟩ := run i y q
  have unused : Unused r T w x := by
    refine ⟨dom x mx,?_⟩
    rintro ⟨j,u⟩
    obtain ⟨t,k⟩ := (g.read B.rows).mp u
    rw [inj.2 j b x k e] at t
    exact B.asymm l t
  exact z.2.2 x mx unused (prio x y mx z.1 ⟨v,mv,h,n⟩)

theorem squareOfPrior (B : Base r) (lim : Limit r b) (prev : PriorSquares r b) :
    ∃ K q, Product r b b K ∧ Injects r q K b := by
  obtain ⟨K,p⟩ := B.toSets.product b b
  obtain ⟨W,o,prio⟩ := ordered B.toSets p lim
  obtain ⟨T,m⟩ := subset B.toSets (a := K) (b := K) (fun _ e => e)
  have dom (x) (mx : r x K) : Located r T x := by
    obtain ⟨y,e,_⟩ := m.1.2.1 x mx
    exact ⟨y,e⟩
  have dp : Formula r (Unused r T) := unusedFormula r T
  obtain ⟨f,run,h|⟨i,mi,h,stop⟩⟩ := B.toSets.recursion (B.succOrd lim.1)
    (selectFormula dp K W) (o.det (Unused r T)) K
  · exact finish B lim prev p prio dom run h
  have hit (x) (mx : r x K) : ∃ j, r j b ∧ Reads r f j x := by
    by_cases used : ∃ j, Reads r f j x
    · obtain ⟨j,e⟩ := used
      have l := inDomain h e
      rcases (B.next _ _).mp mi with n|rfl
      · exact ⟨j,lim.1.1 i n j l,e⟩
      exact ⟨j,l,e⟩
    obtain ⟨y,my,k⟩ := o.pick B.toSets dp (t := f) ⟨x,mx,dom x mx,used⟩
    exact (stop y my k).elim
  obtain ⟨q,l⟩ := firstAppearance B.toSets lim.1 (readFormula r f)
    (fun _ _ _ e k => single h e k) hit
  exact ⟨K,q,p,l⟩

theorem square (B : Base r) (lim : Limit r b) (many : Many r b) :
    ∃ K q, Product r b b K ∧ Injects r q K b := by
  apply squareOfPrior B lim
  intro v mv f d K inj all
  obtain ⟨a,le,va,reg⟩ := many v mv
  apply False.elim
  apply noSquare B.toSets reg va inj
  intro i mi
  exact all i (le.elim (fun t => lim.1.1 a t i mi) (fun t => t ▸ mi))

#print axioms square
end LTF.CHOICE.Collapse.Hartogs
