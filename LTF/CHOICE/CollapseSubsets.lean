import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRankUp

/-! Coding a subset by a two-valued function on a small ordinal.
The characteristic function is recovered by the tail theorem. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {d b A f : X}

theorem injectUp (I : Initial r s i) (h : Injects r f A b) :
    Injects s (i f) (i A) (i b) := by
  refine ⟨oldMap I h.1,?_⟩
  intro x y z e k
  obtain ⟨u,a,rfl,rfl,q⟩ := oldEntry I e
  obtain ⟨v,c,rfl,l,p⟩ := oldEntry I k
  rw [I.inject _ _ l] at p
  exact congrArg i (h.2 _ _ _ q p)

theorem injectBack (I : Initial r s i) (h : Injects s (i f) (i A) (i b)) :
    Injects r f A b :=
  ⟨mapBack I h.1,fun x y _ e k => I.inject x y (h.2 _ _ _ (I.read_up e) (I.read_up k))⟩

theorem Recovers.predicate (short : Recovers r s i d) (I : Initial r s i)
    (S : Sets r) (T : Sets s) (low : r b d)
    {R : Y → Prop} (dp : Unary s R) : ∃ u, ∀ x, r x u ↔ r x b ∧ R (i x) := by
  obtain ⟨a,h⟩ := S.rows.two b b
  have ne : i b ≠ i a := by
    intro eq
    have m := (h b).mpr (.inl rfl)
    rw [I.inject _ _ eq] at m
    exact S.irrefl _ m
  obtain ⟨K,k⟩ := S.rows.two b a
  let D := fun x y => (y = i b ∧ R x) ∨ (y = i a ∧ ¬ R x)
  have pureD : Formula s D := by
    intro Γ instScope x y hx hy
    exact .either (.both (.eq hy (.param (i b))) (dp hx))
      (.both (.eq hy (.param (i a))) (.neg (dp hx)))
  have total : ∀ x, s x (i b) → ∃ y, s y (i K) ∧ D x y := by
    intro x _
    by_cases p : R x
    · exact ⟨_,(I.edge _ _).mp ((k b).mpr (.inl rfl)),.inl ⟨rfl,p⟩⟩
    exact ⟨_,(I.edge _ _).mp ((k a).mpr (.inr rfl)),.inr ⟨rfl,p⟩⟩
  have det : ∀ x, s x (i b) → ∀ y z, s y (i K) → s z (i K) → D x y → D x z → y = z := by
    rintro x _ y z _ _ (⟨e,p⟩|⟨e,n⟩) (⟨q,p'⟩|⟨q,n'⟩)
    · exact e.trans q.symm
    · exact (n' p).elim
    · exact (n p').elim
    exact e.trans q.symm
  obtain ⟨g,m,t⟩ := T.collect pureD total det
  obtain ⟨u,_,rfl⟩ := short b low K g m
  obtain ⟨v,w⟩ := S.sep (fun x => Reads r u x b) (TypedPure.reads (.param u) .root (.param b)) b
  refine ⟨v,?_⟩
  intro x
  apply (w x).trans
  apply and_congr_right
  intro mx
  change Reads r u x b ↔ R (i x)
  rw [oldRead I,t]
  constructor
  · rintro ⟨_,_,p⟩
    exact (p.resolve_right (fun k => ne k.1)).2
  exact fun p => ⟨(I.edge _ _).mp mx,(I.edge _ _).mp ((k b).mpr (.inl rfl)),.inl ⟨rfl,p⟩⟩

theorem Recovers.subset (short : Recovers r s i d) (I : Initial r s i)
    (S : Sets r) (T : Sets s) (low : r b d) (inj : Injects r f A b)
    {x : Y} (sub : Sub s x (i A)) : ∃ y, i y = x := by
  let R := fun j => ∃ z, s z x ∧ Reads s (i f) z j
  have dp : Unary s R := by
    intro Γ instScope j hj
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param x)) (TypedPure.reads (.param (i f)) .top (.wk hj))
  obtain ⟨u,h⟩ := short.predicate I S T low dp
  have dr : TypedPure r id (fun z => ∃ j, Reads r f z j ∧ r j u) := by
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk .root) .top) (.mem .top (.param u))
  obtain ⟨y,k⟩ := S.sep _ dr A
  refine ⟨y,T.ext _ _ ?_⟩
  intro z
  constructor
  · intro m
    obtain ⟨a,ma,rfl⟩ := (initialTrace I _ _).mp m
    obtain ⟨_,j,e,q⟩ := (k a).mp ma
    obtain ⟨v,mv,l⟩ := ((h j).mp q).2
    exact (injectUp I inj).2 v _ _ l (I.read_up e) ▸ mv
  intro m
  obtain ⟨a,ma,rfl⟩ := (initialTrace I _ _).mp (sub z m)
  obtain ⟨j,e,_⟩ := inj.1.2.1 a ma
  exact (I.edge _ _).mp ((k a).mpr
    ⟨ma,j,e,(h j).mpr ⟨inj.1.2.2 a j e,_,m,I.read_up e⟩⟩)

#print axioms Recovers.subset
end LTF.CHOICE.Collapse
