import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseKeys
import LTF.CHOICE.LiftOrder

/-! Inserting one value in a fresh row of a fixed column gives
density for the extension order on the set-coded conditions. -/
namespace LTF.CHOICE.Collapse
open LTF.G LTF.CHOICE.Lift
variable {X : Type} {r : X → X → Prop} {d v K L t x y j : X}

theorem Product.column (p : Product r d v K) (S : Sets r) (mj : r j v) :
    ∃ h, Injects r h d K ∧ ∀ i k, Reads r h i k → OP r i j k := by
  have dp : Formula r (fun i k => OP r i j k) := by
    intro Γ instScope i k hi hk
    exact TypedPure.op hi (.param j) hk
  have total : ∀ i, r i d → ∃ k, r k K ∧ OP r i j k := by
    intro i mi
    obtain ⟨k,op⟩ := S.rows.op i j
    exact ⟨k,(p k).mpr ⟨i,j,mi,mj,op⟩,op⟩
  obtain ⟨h,m,e⟩ := S.collect dp total (fun _ _ _ _ _ _ a b => S.pairEq a b)
  have key (i k) (hit : Reads r h i k) := ((e i k).mp hit).2.2
  exact ⟨h,⟨m,fun i l k u w => (op_unique (key i k u) (key l k w)).1⟩,key⟩

theorem Condition.vacant (h : Condition r d K L t) (p : Product r d v K)
    (S : Sets r) (mj : r j v) :
    ∃ i k, r i d ∧ OP r i j k ∧ r k K ∧ ¬ Located r t k := by
  obtain ⟨f,inj,col⟩ := p.column S mj
  obtain ⟨i,mi,b⟩ := h.small f inj
  obtain ⟨k,e,_⟩ := inj.1.2.1 i mi
  exact ⟨i,k,mi,col i k e,inj.1.2.2 i k e,fun yes => S.irrefl i (b i k e yes)⟩

theorem Small.insert {u : X} (s : Small r d K t) (reg : Regular r d)
    (ext : ∀ k, Located r u k → Located r t k ∨ k = x) : Small r d K u := by
  intro h inj
  obtain ⟨b,mb,old⟩ := s h inj
  by_cases used : ∃ i, Reads r h i x
  · obtain ⟨i,e⟩ := used
    have mi := inDomain inj.1 e
    have larger : ∃ c, r c d ∧ r b c ∧ r i c := by
      rcases reg.limit.1.2.2 b i mb mi with eq|bi|ib
      · obtain ⟨c,mc,l⟩ := reg.limit.2.2 i mi
        exact ⟨c,mc,eq.symm ▸ l,l⟩
      · obtain ⟨c,mc,l⟩ := reg.limit.2.2 i mi
        exact ⟨c,mc,reg.limit.1.2.1 c mc i l b bi,l⟩
      obtain ⟨c,mc,l⟩ := reg.limit.2.2 b mb
      exact ⟨c,mc,l,reg.limit.1.2.1 c mc b l i ib⟩
    obtain ⟨c,mc,bc,ic⟩ := larger
    refine ⟨c,mc,?_⟩
    intro j k q m
    rcases ext k m with l|rfl
    · exact reg.limit.1.2.1 c mc b bc j (old j k q l)
    exact inj.2 i j _ e q ▸ ic
  refine ⟨b,mb,?_⟩
  intro j k q m
  rcases ext k m with l|rfl
  · exact old j k q l
  exact (used ⟨j,q⟩).elim

theorem Condition.insert (h : Condition r d K L t) (S : Sets r) (reg : Regular r d)
    (mx : r x K) (allowed : Reads r L x y) (vacant : ¬ Located r t x) :
    ∃ u, Condition r d K L u ∧ (∀ p, r p t → r p u) ∧ Reads r u x y := by
  obtain ⟨z,pair⟩ := S.rows.op x y
  obtain ⟨a,sing⟩ := S.rows.two z z
  obtain ⟨u,join⟩ := S.rows.join t a
  have mem (p) : r p u ↔ r p t ∨ p = z :=
    (join p).trans (or_congr Iff.rfl ((sing p).trans ⟨fun e => e.elim id id,Or.inl⟩))
  have read (k w) (e : Reads r u k w) : Reads r t k w ∨ k = x ∧ w = y := by
    obtain ⟨p,m,op⟩ := e
    rcases (mem p).mp m with q|rfl
    · exact .inl ⟨p,q,op⟩
    exact .inr (op_unique op pair)
  refine ⟨u,⟨?_,?_,?_⟩,fun p e => (mem p).mpr (.inl e),z,(mem z).mpr (.inr rfl),pair⟩
  · intro p m
    rcases (mem p).mp m with e|rfl
    · exact h.typed p e
    exact ⟨x,y,mx,allowed,pair⟩
  · intro k w b e q
    rcases read k w e with l|⟨eq,ew⟩
    · rcases read k b q with m|⟨eq,_⟩
      · exact h.one k w b l m
      exact (vacant ⟨w,eq ▸ l⟩).elim
    rcases read k b q with m|⟨_,eb⟩
    · exact (vacant ⟨b,eq ▸ m⟩).elim
    exact ew.trans eb.symm
  apply h.small.insert (x := x) reg
  rintro k ⟨w,e⟩
  exact (read k w e).imp (fun t => ⟨w,t⟩) And.left

abbrev Poset (r : X → X → Prop) (d K L : X) := {t // Condition r d K L t}

def extension (r : X → X → Prop) (d K L : X) : Order (Poset r d K L) where
  le p q := ∀ x, r x q.val → r x p.val
  refl _ _ h := h
  trans h k x m := h x (k x m)

def ColumnHit (r : X → X → Prop) (j y t : X) :=
  ∃ i k, OP r i j k ∧ Reads r t k y

theorem columnDense (S : Sets r) (reg : Regular r d) (keys : Product r d v K)
    (mj : r j v) (allowed : ∀ i k, r i d → OP r i j k → Reads r L k y)
    (p : Poset r d K L) :
    (extension r d K L).DenseBelow p (fun q => ColumnHit r j y q.val) := by
  intro q _
  obtain ⟨i,k,mi,op,mk,empty⟩ := q.property.vacant keys S mj
  obtain ⟨u,good,le,hit⟩ := q.property.insert S reg mk (allowed i k mi op) empty
  exact ⟨⟨u,good⟩,le,i,k,op,hit⟩

#print axioms columnDense
end LTF.CHOICE.Collapse
