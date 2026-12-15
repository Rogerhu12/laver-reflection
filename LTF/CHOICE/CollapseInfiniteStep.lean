import LTF.CHOICE.CollapseInfinite

/-! A small square below omega is bounded by regularity. Above
omega the inductive hypothesis compresses the smaller square. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem narrow (S : Sets r) (inj : Injects r f d K)
    (p : Product r u u a) (all : ∀ i, r i b → ∃ x, Reads r f i x ∧ Inside r u x) :
    ∃ g, Injects r g b a := by
  have total (i) (m : r i b) : ∃ x, r x a ∧ Reads r f i x := by
    obtain ⟨x,q,t⟩ := all i m
    exact ⟨x,(p x).mpr t,q⟩
  obtain ⟨g,l,h⟩ := S.collect (readFormula r f) total
    (fun _ _ _ _ _ _ e k => single inj.1 e k)
  exact ⟨g,l,fun x y z e k => inj.2 x y z ((h _ _).mp e).2.2 ((h _ _).mp k).2.2⟩

theorem limitStep (B : Base r) (lim : Limit r b) (reg : Regular r a) (ab : Sub r a b)
    (prev : ∀ u, r u b → Sub r a u → Compressed r u) : Compressed r b := by
  obtain ⟨f,m⟩ := subset B.toSets (a := b) (b := b) (fun _ l => l)
  refine ⟨b,f,lim,fun _ l => l,squareOfPrior B lim ?_,m⟩
  intro u mu g d K inj all
  by_cases lo : r u a
  · exact (noSquare B.toSets reg lo inj (fun i l => all i (ab i l))).elim
  have au : Sub r a u := by
    rcases B.compareOrd reg.limit.1 (lim.1.down mu) with e|l|l
    · rw [e]
      exact fun _ t => t
    · exact lim.1.2.1 u mu _ l
    exact (lo l).elim
  have sq := (prev u mu au).square B.toSets
  obtain ⟨L,p,q,t⟩ := sq
  obtain ⟨_,k⟩ := narrow B.toSets inj q all
  obtain ⟨_,v⟩ := compose B.toSets k t
  exact Square.transport ⟨L,p,q,t⟩ B.toSets (lim.1.1 u mu) v

theorem step (B : Base r) (ord : Ordinal r b) (reg : Regular r a) (ab : Sub r a b)
    (prev : ∀ u, r u b → Sub r a u → Compressed r u) : Compressed r b := by
  by_cases last : ∃ i, r i b ∧ ¬ ∃ j, r j b ∧ r i j
  · obtain ⟨i,mi,n⟩ := last
    have eq : b = B.succ i := by
      apply B.ext
      intro j
      refine Iff.trans ?_ (B.next i j).symm
      constructor
      · intro mj
        exact (ord.2.2 j i mj mi).elim Or.inr
          (fun u => .inl (u.resolve_right (fun p => n ⟨j,mj,p⟩)))
      exact fun h => h.elim (fun z => ord.1 i mi j z) (fun z => z.symm ▸ mi)
    have sub : Sub r a i := by
      intro z mz
      obtain ⟨y,my,l⟩ := reg.limit.2.2 z mz
      have v := ab y my
      rw [eq] at v
      rcases (B.next i y).mp v with t|t
      · exact ord.2.1 i mi y t z l
      exact t ▸ l
    rw [eq]
    exact (prev i mi sub).step B
  have lim : Limit r b :=
    ⟨ord,fun h => reg.limit.2.1 (fun i m => h i (ab i m)),
      fun i mi => Classical.byContradiction (fun n => last ⟨i,mi,n⟩)⟩
  exact limitStep B lim reg ab prev

#print axioms step
end LTF.CHOICE.Collapse.Hartogs
