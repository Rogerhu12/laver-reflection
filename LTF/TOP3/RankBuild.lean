import LTF.TOP3.RankSyntax

/-! Certificates from the two sides of an implication may be
joined before the parent is added. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {K a b c d e g h i j k m n p q r t u v w x y z : M}

theorem promote (s : Names.Covers t u) (h : Rule t c x y) : Rule u c x y := by
  rcases h with ⟨a,e,r⟩|⟨a,b,i,j,v,w,e,p,q,l,h⟩|⟨i,a,p,e,r,f⟩|z
  · exact .inl ⟨a,e,s _ _ r⟩
  · exact .inr (.inl ⟨a,b,i,j,v,w,e,s _ _ p,s _ _ q,l,h⟩)
  · exact .inr (.inr (.inl ⟨i,a,p,e,s _ _ r,f⟩))
  exact .inr (.inr (.inr z))

theorem append (s : Sound t) (h : Rule t c x y) : Graph c x y := by
  obtain ⟨u,e⟩ := Names.insertMark t c (pair x y)
  have k : Names.Covers t u := fun _ _ p => (e _ _).mpr (.inl p)
  refine ⟨u,?_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro a i j r
  rcases (e _ _).mp r with p|⟨f,z⟩
  · exact promote k (s _ _ _ p)
  obtain ⟨l,g⟩ := pair_inj z
  rw [f,l,g]
  exact promote k h

theorem leaf (n : ¬ Nonleaf c) : Graph c (num 0) (num 1) :=
  append (t := num 0) (fun a x y h => (Names.no_mark a (pair x y) h).elim)
    (.inr (.inr (.inr ⟨n,rfl,rfl⟩)))

theorem flip (g : Graph a x y) : Graph (opposite a) y x := by
  obtain ⟨t,s,h⟩ := g
  exact append s (.inl ⟨a,rfl,h⟩)

theorem binder (i : M) (g : Graph a x y) : Graph (quant i a) (S y) y := by
  obtain ⟨t,s,h⟩ := g
  exact append s (.inr (.inr (.inl ⟨i,a,x,rfl,h,rfl⟩)))

theorem implies (l : Graph a i j) (r : Graph b p q) (hx : Higher j p x)
    (hy : Higher i q y) : Graph (arrow a b) x y := by
  obtain ⟨t,s,h⟩ := l
  obtain ⟨u,w,k⟩ := r
  obtain ⟨v,e⟩ := Names.join t u
  have left : Names.Covers t v := fun _ _ g => (e _ _).mpr (.inl g)
  have right : Names.Covers u v := fun _ _ g => (e _ _).mpr (.inr g)
  refine append (t := v) ?_ (.inr (.inl ⟨a,b,i,j,p,q,rfl,left _ _ h,right _ _ k,hx,hy⟩))
  intro c x y read
  rcases (e _ _).mp read with g|g
  · exact promote left (s _ _ _ g)
  exact promote right (w _ _ _ g)

theorem total (c : M) : ∃ x y, Graph c x y := by
  let D := fun c : M => ∃ x y, Graph c x y
  have d : Definable D := by
    unfold Definable D
    exact dp_ex (dp_ex (dpGraph (dt_var 2) (dt_var 1) (dt_var 0)))
  apply strong_induction_on c d
  intro t ih
  by_cases n : Nonleaf t
  · rcases n with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · obtain ⟨x,y,h⟩ := ih a (Height.negSmall _)
      exact ⟨_,_,flip h⟩
    · obtain ⟨x,y,h⟩ := ih a (Height.left ..)
      obtain ⟨u,v,k⟩ := ih b (Height.right ..)
      obtain ⟨p,j⟩ := Higher.total y u
      obtain ⟨q,l⟩ := Higher.total x v
      exact ⟨p,q,implies h k j l⟩
    obtain ⟨x,y,h⟩ := ih a (Height.sub ..)
    exact ⟨_,_,binder i h⟩
  exact ⟨_,_,leaf n⟩

#print axioms total
end LTF.TOP3.Command.Age.Rank
