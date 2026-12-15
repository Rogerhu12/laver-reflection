import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSampleOrder

/-! Index coordinate values by check names for sequence positions.
The graph is partial because a condition may have empty support at
the given coordinate. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {Q : Poset r} {J : Q.Cond → Prop} {N : Network P} {i : X}
  {ρ : Projection P.order Q.order} {W : Samples π μ}

namespace Samples

def LabelAt (W : Samples π μ) (N : Network P) (S : Base r) (Q : Poset r) (i t a n : X) :=
  ∃ y p z j, N.Project i t y ∧ r p P.base ∧ Reads r P.graph y p ∧
    W.mark j p z ∧ Q.checkName S j = a ∧ Reads r z i n

theorem labelFormula (W : Samples π μ) (N : Network P) (S : Base r) (Q : Poset r) (i : X) :
    Formula₃ r (W.LabelAt N S Q i) := by
  intro Γ instScope t a n ht ha hn
  unfold LabelAt
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (Network.pathFormula (r := r) N.cuts (.param i)
      (.wk (.wk (.wk (.wk ht)))) (.wk (.wk (.wk .top))))
    (.both (.mem (.wk (.wk .top)) (.param P.base))
      (.both (TypedPure.reads (.param P.graph) (.wk (.wk (.wk .top))) (.wk (.wk .top)))
        (.both (W.formula .top (.wk (.wk .top)) (.wk .top))
          (.both (Q.checkDef S .top (.wk (.wk (.wk (.wk ha)))))
            (TypedPure.reads (.wk .top) (.param i) (.wk (.wk (.wk (.wk hn)))))))))

theorem labels (W : Samples π μ) (S : Base r) (C : Q.Context J) (h : Route N i ρ) :
    ∃ f : C.Universe, ∀ u v, Reads C.mem f u v ↔
      ∃ s : P.Cond, ρ.project J s ∧ ∃ x : L.Cond, ∃ j n, W.mark j s.val x.val ∧
        Reads r x.val i n ∧ C.check S j = u ∧ C.eval n = v := by
  obtain ⟨t,m,_⟩ := checkBound S Q μ μ
  obtain ⟨b,mt,mb,c⟩ := S.rows.common t L.base
  have low (p a n : X) (e : W.LabelAt N S Q i p a n) : r a b ∧ r n b := by
    obtain ⟨_,_,x,j,_,_,_,k,rfl,z,l,u,v,_,w,d⟩ := e
    have mx := c _ mb x k.2.1
    exact ⟨c _ mt _ (m _ k.1),
      c _ (c _ (c _ mx _ l) _ ((d v).mpr (.inr rfl))) _ ((w n).mpr (.inr rfl))⟩
  obtain ⟨f,g⟩ := relationName C S.toSets (W.labelFormula N S Q i) b low
  refine ⟨f,?_⟩
  intro u v
  apply (g _ _).trans
  constructor
  · rintro ⟨q,mq,_,n,⟨y,p,x,j,w,k,l,e,rfl,d⟩,a,b'⟩
    rw [← (h.cut q y).mp w] at l
    exact ⟨⟨p,k⟩,⟨q,mq,l⟩,⟨x,e.2.1⟩,j,n,e,d,a,b'⟩
  rintro ⟨p,⟨q,mq,l⟩,x,j,n,e,d,a,b'⟩
  exact ⟨q,mq,_,n,⟨_,p.val,x.val,j,(h.cut q _).mpr rfl,p.property,l,e,rfl,d⟩,a,b'⟩

theorem short (S : Base r) (C : Q.Context J) (h : Route N i ρ)
    (g : W.Codes N.image) {d : C.Universe} (lt : C.mem (C.check S μ) d)
    (one : ∀ x : L.Cond, ∀ n m, Reads r x.val i n → Reads r x.val i m → n = m) :
    Short C.mem d (N.Values ρ J i C.eval) := by
  obtain ⟨f,k⟩ := W.labels S C h
  refine ⟨_,f,lt,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨n,⟨p,hp,x,m,w⟩,rfl⟩
      obtain ⟨j,l⟩ := (g p x).mp m
      exact ⟨_,((C.initial S).edge _ _).mp l.1,(k _ _).mpr ⟨p,hp,⟨x,l.2.1⟩,j,n,l,w,rfl,rfl⟩⟩
    rintro ⟨u,_,e⟩
    obtain ⟨p,hp,x,j,n,l,w,_,b⟩ := (k _ _).mp e
    exact ⟨n,⟨p,hp,x.val,(g _ _).mpr ⟨j,l⟩,w⟩,b⟩
  intro u _ v w a b
  obtain ⟨p,hp,x,j,n,l,t,e,rfl⟩ := (k _ _).mp a
  obtain ⟨q,hq,y,j',n',l',t',e',rfl⟩ := (k _ _).mp b
  obtain rfl := C.checkInject S j j' (e.trans e'.symm)
  have eq : x = y := same (ρ.filter C.gen.toFilter) l l' hp hq
  subst y
  exact congrArg C.eval (one x n n' t t')

end Samples
#print axioms Samples.short
end LTF.CHOICE.Lift
