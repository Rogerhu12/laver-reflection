import LTF.CHOICE.CollapseShiftInj

/-! The least ordinal not embeddable in an infinite ordinal
strictly exceeds it and cannot be a successor ordinal. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem subset (S : Sets r) (s : Sub r a b) : ∃ f, Injects r f a b := by
  have p : Formula r (fun x y => x = y) := by
    intro Γ instScope x y hx hy
    exact .eq hx hy
  obtain ⟨f,m,h⟩ := S.collect (P := fun x y => x = y) (a := a) (b := b) p
    (fun x mx => ⟨x,s x mx,rfl⟩) (fun _ _ _ _ _ _ e q => e.symm.trans q)
  exact ⟨f,m,fun x y z e k => ((h _ _).mp e).2.2.trans ((h _ _).mp k).2.2.symm⟩

theorem limit (B : Base r) (lim : Limit r b) :
    ∃ d, Limit r d ∧ r b d ∧ Strict r b d ∧ ∀ u, r u d → ∃ f, Injects r f u b := by
  obtain ⟨d,ord,e,l⟩ := leastBound B b
  have m : r b d := by
    rcases B.compareOrd lim.1 ord with eq|k|k
    · apply False.elim
      apply e
      exact subset B.toSets (by rw [eq]; exact fun _ t => t)
    · exact k
    exact (e (subset B.toSets (lim.1.1 _ k))).elim
  refine ⟨d,⟨ord,fun h => h b m,?_⟩,m,e,l⟩
  intro i mi
  apply Classical.byContradiction
  intro no
  have eq : d = B.succ i := by
    apply B.ext
    intro j
    refine Iff.trans ?_ (B.next i j).symm
    constructor
    · intro mj
      exact (ord.2.2 j i mj mi).elim Or.inr
        (fun u => .inl (u.resolve_right (fun p => no ⟨j,mj,p⟩)))
    exact fun h => h.elim (fun z => ord.1 i mi j z) (fun z => z.symm ▸ mi)
  obtain ⟨f,h⟩ := l i mi
  apply e
  rw [eq]
  exact extend B lim h

#print axioms limit
end LTF.CHOICE.Collapse.Hartogs
