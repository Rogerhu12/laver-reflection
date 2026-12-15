import LTF.CHOICE.Scope
import LTF.CHOICE.IterateTotal

namespace LTF.CHOICE.Arithmetic
open G Poset
variable {X : Type} {r : X → X → Prop} {b : X → Prop} {d : X → X → Prop}
  {x y z t : X} (B : Base r)

include B

theorem iterUnique (ind : InductiveSet r t) (start : Seed r b) (op : Operation r d)
    (n : Natural r x) (u : Iterate r b d x y) (v : Iterate r b d x z) : y = z := by
  obtain ⟨D,f,o,_,af,e,⟨a,ba,ia⟩,rf,sf⟩ := u
  obtain ⟨E,g,w,_,ag,l,⟨c,bc,ic⟩,rg,sg⟩ := v
  let Q := fun i => (r i x ∨ i = x) → ∀ s h, Reads r f i s → Reads r g i h →
    Natural r s ∧ s = h
  have dQ : TypedPure r id Q := by
    unfold Q
    apply TypedPure.imp (.either (.mem .root (.param x)) (.eq .root (.param x)))
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param f) (.wk (.wk .root)) (.wk .top))
      (.imp (TypedPure.reads (.param g) (.wk (.wk .root)) .top)
        (.both (natDef (.wk .top)) (.eq (.wk .top) .top)))
  suffices Q x from (this (.inr rfl) y z rf rg).2
  refine B.induct dQ ?_ x
  intro i ih h s j m k
  have ni : Natural r i := h.elim (below B ind n) (fun eq => eq.symm ▸ n)
  rcases peel B ind ni with emp|⟨p,hp,e'⟩
  · have e₁ := B.ext i o (fun q => iff_of_false (emp q) (e q))
    have e₂ := B.ext i w (fun q => iff_of_false (emp q) (l q))
    rw [e₁] at m
    rw [e₂] at k
    obtain ⟨a',na,h'⟩ := start.total
    rw [af.single m ia,ag.single k ic,start.single a a' ba h',start.single c a' bc h']
    exact ⟨na,rfl⟩
  have px : r p x := by
    rcases h with h|h
    · exact closed B ind n i h p hp
    rwa [h] at hp
  obtain ⟨i₁,a₁,b₁,l₁,f₁,g₁,d₁⟩ := sf p px
  obtain ⟨i₂,a₂,b₂,l₂,f₂,g₂,d₂⟩ := sg p px
  have ei := B.ext i₁ i (fun q => (l₁ q).trans (e' q).symm)
  have ej := B.ext i₂ i (fun q => (l₂ q).trans (e' q).symm)
  rw [ei] at g₁
  rw [ej] at g₂
  obtain ⟨nu,eq⟩ := ih p hp (.inl px) _ _ f₁ f₂
  rw [← eq] at d₂
  obtain ⟨b',nb,d'⟩ := op.total _ nu
  rw [af.single m g₁,ag.single k g₂,op.single _ nu _ _ d₁ d',op.single _ nu _ _ d₂ d']
  exact ⟨nb,rfl⟩

theorem iterOp (ind : InductiveSet r t) (start : Seed r b) (op : Operation r d) :
    Operation r (Iterate r b d) :=
  ⟨iterDef start.pure op.pure,fun _ => iterTotal B ind start op,
    fun _ n _ _ => iterUnique B ind start op n⟩

theorem nextOp : Operation r (Next r) := by
  refine ⟨?_,?_,fun _ _ y z h k => B.ext y z (fun q => (h q).trans (k q).symm)⟩
  · intro Γ instScope a v h k
    exact nextDef h k
  intro a n
  obtain ⟨y,k⟩ := nextExists B a
  exact ⟨y,succ B n k,k⟩

theorem emptySeed (ind : InductiveSet r t) : Seed r (EmptyAt r) := by
  obtain ⟨x,_,h⟩ := ind.1
  exact ⟨emptyDef,⟨x,zero B h,h⟩,fun y z i k => B.ext y z (fun a => iff_of_false (i a) (k a))⟩

theorem oneSeed (ind : InductiveSet r t) : Seed r (One r) := by
  obtain ⟨x,n,h⟩ := (emptySeed B ind).total
  obtain ⟨y,k,l⟩ := (nextOp B).total x n
  refine ⟨?_,⟨y,k,x,h,l⟩,?_⟩
  · intro Γ instScope v hv
    unfold One
    apply TypedPure.ex
    exact .both (emptyDef .top) (nextDef .top (.wk hv))
  rintro a b ⟨c,i,m⟩ ⟨u,e,j⟩
  rw [← (emptySeed B ind).single _ _ i e] at j
  exact (nextOp B).single _ (zero B i) _ _ m j

#print axioms iterOp
end LTF.CHOICE.Arithmetic
