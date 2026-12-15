import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseDomain

/-! The well-order used for collapse keys is internal.  Two
applications of foundation suffice to minimize the coordinates. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {K d v : X}

def Product (r : X → X → Prop) (d v K : X) :=
  ∀ p, r p K ↔ ∃ i j, r i d ∧ r j v ∧ OP r i j p

theorem Sets.product (S : Sets r) (d v : X) : ∃ K, Product r d v K := by
  obtain ⟨t,md,mv,cl⟩ := S.rows.common d v
  obtain ⟨box,cover⟩ := S.rows.box t
  let A := fun p => ∃ i j, r i d ∧ r j v ∧ OP r i j p
  have dp : TypedPure r id A := by
    unfold A
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param d)) (.both (.mem .top (.param v))
      (TypedPure.op (.wk .top) .top (.wk (.wk .root))))
  obtain ⟨K,h⟩ := S.sep A dp box
  refine ⟨K,?_⟩
  intro p
  apply (h p).trans
  refine ⟨And.right,?_⟩
  rintro ⟨i,j,mi,mj,op⟩
  obtain ⟨q,m,e⟩ := cover i j (cl d md i mi) (cl v mv j mj)
  exact ⟨S.pairEq e op ▸ m,i,j,mi,mj,op⟩

theorem Product.coords (p : Product r d v K) {x i j : X}
    (m : r x K) (e : OP r i j x) : r i d ∧ r j v := by
  obtain ⟨a,b,ma,mb,q⟩ := (p x).mp m
  obtain ⟨rfl,rfl⟩ := op_unique e q
  exact ⟨ma,mb⟩

def Lex (r : X → X → Prop) (x y : X) :=
  ∃ i j k l, OP r i j x ∧ OP r k l y ∧ (r i k ∨ i = k ∧ r j l)

theorem lexFormula (r : X → X → Prop) : Formula r (Lex r) := by
  intro Γ instScope x y hx hy
  unfold Lex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk (.wk (.wk .top))) (.wk (.wk .top)) (.wk (.wk (.wk (.wk hx)))))
    (.both (TypedPure.op (.wk .top) .top (.wk (.wk (.wk (.wk hy)))))
      (.either (.mem (.wk (.wk (.wk .top))) (.wk .top))
        (.both (.eq (.wk (.wk (.wk .top))) (.wk .top)) (.mem (.wk (.wk .top)) .top))))

theorem Product.compare (p : Product r d v K) (S : Sets r)
    (a : Ordinal r d) (b : Ordinal r v) {x y : X} (mx : r x K) (my : r y K) :
    x = y ∨ Lex r x y ∨ Lex r y x := by
  obtain ⟨i,j,mi,mj,q⟩ := (p x).mp mx
  obtain ⟨k,l,mk,ml,t⟩ := (p y).mp my
  rcases a.2.2 i k mi mk with e|m|m
  · subst k
    rcases b.2.2 j l mj ml with h|n|n
    · subst l
      exact .inl (S.pairEq q t)
    · exact .inr (.inl ⟨i,j,i,l,q,t,.inr ⟨rfl,n⟩⟩)
    exact .inr (.inr ⟨i,l,i,j,t,q,.inr ⟨rfl,n⟩⟩)
  · exact .inr (.inl ⟨i,j,k,l,q,t,.inl m⟩)
  exact .inr (.inr ⟨k,l,i,j,t,q,.inl m⟩)

theorem Product.minimum (p : Product r d v K) (S : Sets r)
    (a : Ordinal r d) (b : Ordinal r v) (s : X) (sub : ∀ x, r x s → r x K)
    (ne : ∃ x, r x s) : ∃ x, r x s ∧ ∀ y, r y s → ¬ Lex r y x := by
  have dp : TypedPure r id (fun i => ∃ j, Reads r s i j) := by
    apply TypedPure.ex
    exact TypedPure.reads (.param s) (.wk .root) .top
  obtain ⟨z,mz⟩ := ne
  obtain ⟨i,j,mi,_,op⟩ := (p z).mp (sub z mz)
  obtain ⟨k,_,⟨w,q,mq,oq⟩,first⟩ := S.least dp a.1 ⟨i,mi,j,z,mz,op⟩
  have mw := (p.coords (sub q mq) oq).2
  obtain ⟨l,_,⟨x,mx,ox⟩,second⟩ := S.least (P := Reads r s k)
    (TypedPure.reads (.param s) (.param k) .root) b.1 ⟨w,mw,q,mq,oq⟩
  refine ⟨x,mx,?_⟩
  rintro y my ⟨i',j',k',l',oy,eq,sm⟩
  obtain ⟨e,h⟩ := op_unique eq ox
  subst k' l'
  rcases sm with u|⟨u,m⟩
  · exact first i' u ⟨j',y,my,oy⟩
  subst i'
  exact second j' m ⟨y,my,oy⟩

theorem Product.ordered (p : Product r d v K) (S : Sets r)
    (a : Ordinal r d) (b : Ordinal r v) : ∃ W, WellOrdered r K W := by
  obtain ⟨W,_,read⟩ := S.pack (lexFormula r) K K
  refine ⟨W,⟨?_,?_⟩⟩
  · intro x y mx my
    rcases p.compare S a b mx my with e|h|h
    · exact .inl e
    · exact .inr (.inl ((read x y).mpr ⟨mx,my,h⟩))
    exact .inr (.inr ((read y x).mpr ⟨my,mx,h⟩))
  intro s sub ne
  obtain ⟨x,m,h⟩ := p.minimum S a b s sub ne
  exact ⟨x,m,fun y my l => h y my ((read y x).mp l).2.2⟩

theorem Product.criterion (p : Product r d v K) (S : Sets r)
    (reg : Regular r d) (b : Ordinal r v) {t : X} (typed : ∀ x, Located r t x → r x K) :
    Small r d K t ↔ Enumerated r d K t := by
  obtain ⟨W,h⟩ := p.ordered S reg.limit.1 b
  exact domainCriterion S reg h typed

#print axioms Product.criterion
end LTF.CHOICE.Collapse
