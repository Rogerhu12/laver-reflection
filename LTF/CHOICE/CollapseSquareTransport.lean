import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSuccessor

/-! The square bound is inherited by any larger ordinal admitting
an injection into the given ordinal. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Square (r : X → X → Prop) (a : X) :=
  ∃ K q, Product r a a K ∧ Injects r q K a

theorem compose {L : X} (S : Sets r) (m : Injects r f a K) (n : Injects r g K L) :
    ∃ h, Injects r h a L := by
  obtain ⟨h,k,e⟩ := S.compose m.1 n.1
  have read (x z) (l : Reads r h x z) : ∃ y, Reads r f x y ∧ Reads r g y z := by
    obtain ⟨y,q,_⟩ := m.1.2.1 x (inDomain k l)
    obtain ⟨v,p,_⟩ := n.1.2.1 y (m.1.2.2 _ _ q)
    exact ⟨y,q,single k (e _ _ _ q p) l ▸ p⟩
  refine ⟨h,k,?_⟩
  intro x y z p q
  obtain ⟨i,l,t⟩ := read x z p
  obtain ⟨j,o,s⟩ := read y z q
  rw [n.2 j i _ s t] at o
  exact m.2 _ _ _ l o

def PairMap (r : X → X → Prop) (f x y : X) :=
  ∃ i j u v, OP r i j x ∧ Reads r f i u ∧ Reads r f j v ∧ OP r u v y

theorem pairMap {L : X} (S : Sets r) (p : Product r a a K) (q : Product r b b L)
    (h : Injects r f a b) : ∃ g, Injects r g K L := by
  have dp : Formula r (PairMap r f) := by
    intro Γ instScope x y hx hy
    unfold PairMap
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.op (.wk (.wk (.wk .top))) (.wk (.wk .top)) (.wk (.wk (.wk (.wk hx)))))
      (.both (TypedPure.reads (.param f) (.wk (.wk (.wk .top))) (.wk .top))
        (.both (TypedPure.reads (.param f) (.wk (.wk .top)) .top)
          (TypedPure.op (.wk .top) .top (.wk (.wk (.wk (.wk hy)))))))
  have hit (x) (mx : r x K) : ∃ y, r y L ∧ PairMap r f x y := by
    obtain ⟨i,j,mi,mj,k⟩ := (p x).mp mx
    obtain ⟨u,e,_⟩ := h.1.2.1 _ mi
    obtain ⟨v,m,_⟩ := h.1.2.1 _ mj
    obtain ⟨y,l⟩ := S.rows.op u v
    exact ⟨y,(q y).mpr ⟨u,v,h.1.2.2 _ _ e,h.1.2.2 _ _ m,l⟩,i,j,u,v,k,e,m,l⟩
  have one : ∀ x, r x K → ∀ y z, r y L → r z L → PairMap r f x y → PairMap r f x z → y = z := by
    rintro _ _ _ _ _ _ ⟨i,j,u,v,k,e,m,l⟩ ⟨i',j',u',v',k',e',m',l'⟩
    obtain ⟨rfl,rfl⟩ := op_unique k k'
    rw [single h.1 e' e,single h.1 m' m] at l'
    exact S.pairEq l l'
  obtain ⟨g,w,eq⟩ := S.collect dp hit one
  refine ⟨g,w,?_⟩
  intro x y z m n
  obtain ⟨i,j,u,v,k,e,t,l⟩ := ((eq x z).mp m).2.2
  obtain ⟨i',j',u',v',k',e',t',l'⟩ := ((eq y z).mp n).2.2
  obtain ⟨rfl,rfl⟩ := op_unique l l'
  rw [h.2 i' i _ e' e,h.2 j' j _ t' t] at k'
  exact S.pairEq k k'

theorem Square.transport (h : Square r a) (S : Sets r)
    (s : Sub r a b) (e : Injects r f b a) : Square r b := by
  obtain ⟨K,q,p,m⟩ := h
  obtain ⟨L,v⟩ := S.product b b
  obtain ⟨_,k⟩ := pairMap S v p e
  obtain ⟨g,l⟩ := compose S k m
  exact ⟨L,g,v,⟨l.1.1,l.1.2.1,fun i x d => s x (l.1.2.2 i x d)⟩,l.2⟩

#print axioms Square.transport
end LTF.CHOICE.Collapse.Hartogs
