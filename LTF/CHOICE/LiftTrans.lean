import LTF.CHOICE.Scope
import LTF.CHOICE.LiftValid

/-! Transitivity at a coordinate uses the comparison of the actual
truncated conditions. No external induction through an ordinal of
the ground model is involved. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}

private theorem single (D : Policy P) (h : D.Good i f x) (m : r k D.tail) :
    ∀ a b, Reads r x k a → Reads r x k b → a = b := by
  obtain ⟨_,_,e⟩ := h.1
  exact e.2.2 _ m

theorem Valid.trans (S : Sets r) (w : Run D f t) (G : Geometry D)
    (d : Prescribed D A levels tail direct) (ord : Ordinal r t)
    (cl : Closed r i) (below : ∀ j, r j i → r j t) (ih : ∀ j, r j i → Valid D f j)
    (hx : D.Good i f x) (hy : D.Good i f y)
    (l : D.Le i f x y) (m : D.Le i f y z) : D.Le i f x z := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,q,mp,mq,a,b,k⟩ := l.1
    obtain ⟨q',s,mq',ms,b',c,n⟩ := m.1
    have e : q = q' := congrArg Subtype.val (G.sameHead S ⟨q,mq⟩ ⟨q',mq'⟩ b b')
    subst q'
    exact ⟨p,s,mp,ms,a,c,P.trans mp mq ms k n⟩
  intro j e b
  obtain ⟨Q,o,q⟩ := (ih _ b).read S w (below _ b)
  obtain ⟨u,cx⟩ := Stock.trim S j x
  obtain ⟨v,cy⟩ := Stock.trim S j y
  let p : Q.Cond := ⟨u,(q.1 _).mpr (G.good e hx cx)⟩
  let p' : Q.Cond := ⟨v,(q.1 _).mpr (G.good e hy cy)⟩
  have pp : Q.order.le p p' := (q.2.2 u v).mpr
    ⟨p.property,p'.property,restrictLe G d.hereditary (ord.2.1 _ (below _ b)) cl b e cx cy l⟩
  have lx := (d.order (p := p) (y := y) o cx (single D hx e)).mp (l.2 j e b)
  have ly := (d.order (p := p') (y := z) o cy (single D hy e)).mp (m.2 j e b)
  apply (d.order (p := p) (y := z) o cx (single D hx e)).mpr
  intro H C hp n r' a h
  obtain ⟨v',k,w'⟩ := ly C (C.gen.up pp hp) n r' a h
  exact lx C hp v' k a w'

theorem validStep (S : Sets r) (w : Run D f t) (G : Geometry D)
    (d : Prescribed D A levels tail direct) (ord : Ordinal r t)
    (cl : Closed r i) (below : ∀ j, r j i → r j t)
    (ih : ∀ j, r j i → Valid D f j) : Valid D f i := by
  intro a b h
  constructor
  · intro x m
    exact (h.2.2 x x).mpr ⟨m,m,Valid.refl S w G d below ih ((h.1 x).mp m)⟩
  intro x y z mx my mz l k
  exact (h.2.2 x z).mpr ⟨mx,mz,Valid.trans S w G d ord cl below ih
    ((h.1 x).mp mx) ((h.1 y).mp my) ((h.2.2 x y).mp l).2.2 ((h.2.2 y z).mp k).2.2⟩

theorem valid (S : Base r) (w : Run D f t) (G : Geometry D)
    (d : Prescribed D A levels tail direct) (ord : Ordinal r t) :
    Valid D f t ∧ ∀ i, r i t → Valid D f i := by
  have dp : TypedPure r id (fun i => r i t → Valid D f i) :=
    .imp (.mem .root (.param t)) (validFormula D f .root)
  have prev : ∀ i, r i t → Valid D f i := by
    intro z
    refine S.induct dp ?_ z
    intro i ih m
    exact validStep S.toSets w G d ord (ord.2.1 i m) (ord.1 i m)
      (fun j l => ih j l (ord.1 i m j l))
  exact ⟨validStep S.toSets w G d ord ord.1 (fun _ l => l) prev,prev⟩

#print axioms valid
end LTF.CHOICE.Lift.Iteration
