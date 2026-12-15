import LTF.CHOICE.Scope
import LTF.CHOICE.Recipe

namespace LTF.CHOICE.Syntax.Recipe
open G
variable {A : Recipe} {X : Type} {r : X → X → Prop} {S t i γ d ν K L U b g z : X}

theorem writeUnique (B : Base r) {w : X} (p : A.Write r t S z) (q : A.Write r t S w) : z = w := by
  obtain ⟨γ,d,ν,K,L,U,b,g,u,h,_,a,o,m,j,n⟩ := p
  obtain ⟨γ',d',ν',K',L',U',b',g',v,h',_,a',_,m',j',n'⟩ := q
  obtain ⟨rfl,rfl⟩ := A.order.unique B a a'
  obtain rfl := h.unique B h'
  have ed : d = d' := Quota.unique (P := o.poset) m B m'
  subst d'
  obtain rfl := j.unique B j'
  obtain ⟨rfl,rfl,rfl⟩ := A.rise.unique B o.poset j.1.1.1.1 n n'
  exact u.eq B v

abbrev Log (A : Recipe) (r : X → X → Prop) (S t : X) := Recursion.Prefix r (A.Write r) t S

namespace Log
variable (h : A.Log r S t)
include h

theorem one (i : X) (l : r i t) : ∀ a b, Reads r S i a → Reads r S i b → a = b :=
  fun _ _ u v => (h.2 i l _ u).2 _ (h.2 i l _ v).1

theorem total (i : X) (l : r i t) : ∃ γ d ν k m p a b, Fields r S i γ d ν k m p a b := by
  obtain ⟨z,e⟩ := h.1 i l
  obtain ⟨γ,d,ν,k,m,p,a,b,v,_⟩ := (h.2 i l z e).1
  exact ⟨γ,d,ν,k,m,p,a,b,z,e,v⟩

theorem line (m : r i t) (a : Fields r S i γ d ν K L U b g) :
    A.Line r S i γ d ν K L U b g := by
  obtain ⟨z,e,u⟩ := a
  obtain ⟨γ',d',ν',K',L',U',b',g',v,w⟩ := (h.2 i m z e).1
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := u.unique v
  exact w

theorem growth (B : Base r) : Growth r S t := by
  constructor
  · intro i m
    obtain ⟨γ,d,ν,k,l,p,b,g,u⟩ := h.total i m
    exact ⟨γ,ν,d,k,l,p,b,g,u⟩
  · rintro i γ ν m ⟨_,_,_,_,_,_,u⟩
    obtain ⟨_,o,_,_,_,c,_⟩ := h.line m u
    have k := (B.memStage c.1.1.1.1 γ).mp (c.1.lower B).2.2.2
    rw [B.rankOrdinal o] at k
    exact ⟨k,c.1.1⟩
  rintro i j γ ν μ w l m u ⟨_,_,_,_,_,_,v⟩
  exact (h.line m v).1.bound l u

theorem defined (B : Base r) (o : Ordinal r t) (m : r i t) (a : Reads r S i z) :
    A.Defined r i z := by
  obtain ⟨f,w,total⟩ := Recursion.merge B A.rule.extendRule (x := t)
    (fun j _ => Recursion.recursion B A.rule.extendRule j)
  let P := fun j => r j t → ∀ y, Reads r S j y → Reads r f j y
  have dp : TypedPure r id P := by
    unfold P
    apply TypedPure.imp (.mem .root (.param t))
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param S) (.wk .root) .top)
      (TypedPure.reads (.param f) (.wk .root) .top)
  suffices P i from ⟨f,w,this m z a⟩
  apply B.induct dp
  intro j ih low y read
  have same : Recursion.SameAt r j S f := by
    intro k b x
    have e := o.1 _ low _ b
    refine ⟨ih _ b e _,?_⟩
    intro g
    obtain ⟨u,s⟩ := h.1 k e
    rw [Recursion.agree B A.rule.extendRule w w g (ih k b e u s)]
    exact s
  obtain ⟨u,g⟩ := total j low
  have eq := A.rule.extendRule.single (f := f)
    (Or.inl (A.rule.change same (h.2 j low y read))) (w j u g).2
  rwa [eq]

end Log
#print axioms Log.defined
end LTF.CHOICE.Syntax.Recipe
