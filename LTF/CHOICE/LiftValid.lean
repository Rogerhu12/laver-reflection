import LTF.CHOICE.Scope
import LTF.CHOICE.LiftRestrict

/-! Validity is first expressed as a pure predicate on the output
sets. This permits ground induction on the internal stages even for
an externally ill-founded model. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

def Ordered (r : X → X → Prop) (a b : X) :=
  (∀ x, r x a → Reads r b x x) ∧
    ∀ x y z, r x a → r y a → r z a → Reads r b x y → Reads r b y z → Reads r b x z

theorem orderedFormula (r : X → X → Prop) : Formula r (Ordered r) := by
  intro Δ instScope a b ha hb
  unfold Ordered
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.wk ha)) (TypedPure.reads (.wk hb) .top .top)
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  have u := SlotVar.wk (SlotVar.wk (SlotVar.wk ha))
  have v := SlotVar.wk (SlotVar.wk (SlotVar.wk hb))
  exact .imp (.mem (.wk (.wk .top)) u)
    (.imp (.mem (.wk .top) u)
      (.imp (.mem .top u)
        (.imp (TypedPure.reads v (.wk (.wk .top)) (.wk .top))
          (.imp (TypedPure.reads v (.wk .top) .top) (TypedPure.reads v (.wk (.wk .top)) .top)))))

def Valid (D : Policy P) (f i : X) := ∀ a b, D.Result i f a b → Ordered r a b

theorem validFormula (D : Policy P) (f : X) : Unary r (Valid D f) := by
  intro Δ instScope i hi
  unfold Valid
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (D.resultFormula (.wk (.wk hi)) (.param f) (.wk .top) .top)
    (orderedFormula r (.wk .top) .top)

def Ordered.poset (h : Ordered r a b) : Poset r where
  base := a
  graph := b
  refl := h.1
  trans := fun {x y z} => h.2 x y z

variable {D : Policy P}

theorem Valid.read (h : Valid D f i) (S : Sets r) (w : Run D f t) (l : r i t) :
    ∃ Q : Poset r, Reports r f i Q ∧ D.Result i f Q.base Q.graph := by
  obtain ⟨a,b,k⟩ := w.result l
  exact ⟨(h a b k).poset,w.entry l S k,k⟩

theorem Valid.refl (S : Sets r) (w : Run D f t) (G : Geometry D)
    {A : Parameters X} {levels tail direct : X}
    (d : Prescribed D A levels tail direct)
    (below : ∀ j, r j i → r j t) (ih : ∀ j, r j i → Valid D f j)
    (h : D.Good i f x) : D.Le i f x x := by
  obtain ⟨p,k,a⟩ := h.1
  refine ⟨⟨p,p,k,k,a,a,P.refl p k⟩,?_⟩
  intro j m l
  obtain ⟨Q,o,b⟩ := (ih _ l).read S w (below _ l)
  obtain ⟨u,c⟩ := Stock.trim S j x
  let q : Q.Cond := ⟨u,(b.1 _).mpr (G.good m h c)⟩
  apply (d.order (y := x) (p := q) o c (a.2.2 _ m)).mpr
  intro H C hp n e z y
  exact ⟨n,e,y⟩

#print axioms Valid.refl
end LTF.CHOICE.Lift.Iteration
