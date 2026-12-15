import LTF.CHOICE.Scope
import LTF.CHOICE.LiftRelation

/-! Below an image cut, old conditions can be replaced by their small
prefixes before counting coordinate values. The resulting partial
graph is a set in the quotient extension. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {H : Q.Cond → Prop} {token : X}

namespace Network

def Rel (D : Network P) (token i t x n : X) :=
  ∃ y p z, D.Project i t y ∧ r p P.base ∧ Reads r P.graph y p ∧
    Reads r token p x ∧ Reads r D.image p z ∧ Reads r z i n

theorem relFormula (D : Network P) (token i : X) : Formula₃ r (D.Rel token i) := by
  intro Δ instScope t x n ht hx hn
  unfold Rel
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (pathFormula (r := r) D.cuts (.param i) (.wk (.wk (.wk ht))) (.wk (.wk .top)))
    (.both (.mem (.wk .top) (.param P.base))
      (.both (TypedPure.reads (.param P.graph) (.wk (.wk .top)) (.wk .top))
        (.both (TypedPure.reads (.param token) (.wk .top) (.wk (.wk (.wk hx))))
          (.both (TypedPure.reads (.param D.image) (.wk .top) .top)
            (TypedPure.reads .top (.param i) (.wk (.wk (.wk hn))))))))

private theorem rightBound {f x y : X} (c : Closed r b) (e : r f b)
    (m : Reads r f x y) : r y b := by
  obtain ⟨a,j,u,v,_,d,z⟩ := m
  exact c _ (c _ (c _ e _ j) _ ((z v).mpr (.inr rfl))) _ ((d y).mpr (.inr rfl))

theorem relGraph (C : Q.Context H) (s : Sets r) (h : Stage D i π) (token : X) :
    ∃ e : C.Universe, ∀ u v, Reads C.mem e u v ↔
      ∃ p : P.Cond, π.project H p ∧ ∃ x n, Reads r token p.val x ∧ D.Label i p n ∧
        C.eval x = u ∧ C.eval n = v := by
  obtain ⟨t,a,b,cl⟩ := s.rows.common token D.image
  have low (p x y : X) (m : D.Rel token i p x y) : r x t ∧ r y t := by
    obtain ⟨_,_,_,_,_,_,u,v,w⟩ := m
    exact ⟨rightBound cl a u,rightBound cl (rightBound cl b v) w⟩
  obtain ⟨e,g⟩ := relationName C s (D.relFormula token i) t low
  refine ⟨e,?_⟩
  intro u v
  apply (g _ _).trans
  constructor
  · rintro ⟨q,m,x,n,⟨y,p,z,j,l,k,b,c,d⟩,f,o⟩
    rw [← (h.cut q y).mp j] at k
    exact ⟨⟨p,l⟩,⟨q,m,k⟩,x,n,b,⟨z,c,d⟩,f,o⟩
  rintro ⟨p,⟨q,m,k⟩,x,n,b,⟨z,c,d⟩,f,o⟩
  exact ⟨q,m,x,n,⟨_,p.val,z,(h.cut q _).mpr rfl,p.property,k,b,c,d⟩,f,o⟩

end Network

variable (C : Q.Context H)

/-- The token associated to an old condition is a name for its
restriction. Equality of two such tokens fixes this coordinate. -/
structure Captures (C : Q.Context H) (D : Network P) (i token : X)
    (B : C.Universe) : Prop where
  read : ∀ p : P.Cond, ∃ x, Reads r token p.val x ∧ C.mem (C.eval x) B
  agree : ∀ (p q : P.Cond) x y n m, Reads r token p.val x → Reads r token q.val y →
    C.eval x = C.eval y → D.Label i p n → D.Label i q m → n = m

theorem Captures.short {B d j h : C.Universe}
    (a : Captures C D i token B) (s : Sets r) (e : Sets C.mem)
    (k : Stage D i π) (l : C.mem j d) (inj : Injects C.mem h B j) :
    Short C.mem d (D.Values π H i C.eval) := by
  obtain ⟨f,g⟩ := Network.relGraph C s k token
  refine shortOfRelation (f := f) e l inj ?_ ?_
  · intro y
    constructor
    · rintro ⟨n,⟨p,t,m⟩,rfl⟩
      obtain ⟨x,u,v⟩ := a.read p
      exact ⟨_,v,(g _ _).mpr ⟨p,t,x,n,u,m,rfl,rfl⟩⟩
    rintro ⟨x,_,u⟩
    obtain ⟨p,t,_,n,_,m,_,b⟩ := (g _ _).mp u
    exact ⟨n,⟨p,t,m⟩,b⟩
  intro w _ y z q u
  obtain ⟨p,_,x,n,b,c,v,y'⟩ := (g _ _).mp q
  obtain ⟨p',_,x',n',b',c',v',z'⟩ := (g _ _).mp u
  have eq := a.agree p p' x x' n n' b b' (v.trans v'.symm) c c'
  exact y'.symm.trans ((congrArg C.eval eq).trans z')

#print axioms Captures.short
end LTF.CHOICE.Lift
