import LTF.CHOICE.Scope
import LTF.CHOICE.Iterate

namespace LTF.CHOICE.Arithmetic
open G Poset
variable {X : Type} {r : X → X → Prop} {b : X → Prop} {d : X → X → Prop}
  {x y z u v t a f D : X} (B : Base r)

include B

theorem nextExists (x : X) : ∃ y, Next r x y := by
  obtain ⟨p,h⟩ := B.rows.two x x
  obtain ⟨y,k⟩ := B.rows.join x p
  exact ⟨y,fun z => (k z).trans (or_congr Iff.rfl ((h z).trans ⟨fun a => a.elim id id,Or.inl⟩))⟩

theorem appendFunction (h : FunctionOn r f x) (step : Next r x y) (v : X) :
    ∃ g, FunctionOn r g y ∧ Reads r g x v ∧ ∀ i w, Reads r f i w → Reads r g i w := by
  obtain ⟨p,o⟩ := B.rows.op x v
  obtain ⟨s,k⟩ := B.rows.two p p
  obtain ⟨g,j⟩ := B.rows.join f s
  have split (q : X) (e : r q g) : r q f ∨ q = p :=
    ((j q).mp e).imp_right (fun m => ((k q).mp m).elim id id)
  have inc (i w : X) (e : Reads r f i w) : Reads r g i w := by
    obtain ⟨q,m,l⟩ := e
    exact ⟨q,(j _).mpr (.inl m),l⟩
  have read {i w} (e : Reads r g i w) : Reads r f i w ∨ (i = x ∧ w = v) := by
    obtain ⟨q,m,l⟩ := e
    rcases split _ m with e|k'
    · exact .inl ⟨q,e,l⟩
    subst q
    exact .inr (op_unique l o)
  have new : Reads r g x v := ⟨p,(j _).mpr (.inr ((k _).mpr (.inl rfl))),o⟩
  refine ⟨g,⟨?_,?_⟩,new,inc⟩
  · intro q m
    rcases split _ m with e|eq
    · obtain ⟨i,l,w,u⟩ := h.1 q e
      exact ⟨i,(step _).mpr (.inl l),w,u⟩
    subst q
    exact ⟨x,(step _).mpr (.inr rfl),v,o⟩
  intro i l
  rcases (step i).mp l with e|rfl
  · obtain ⟨w,u,a⟩ := h.2 _ e
    refine ⟨w,inc _ _ u,?_⟩
    intro z m
    rcases read m with v'|⟨rfl,_⟩
    · exact a z v'
    exact (B.irrefl _ e).elim
  refine ⟨v,new,?_⟩
  intro w m
  rcases read m with e|⟨_,l⟩
  · exact (B.irrefl _ (h.dom e)).elim
  exact l.symm

theorem iterStart (e : EmptyAt r x) (k : b a) : Iterate r b d x a := by
  obtain ⟨D,l⟩ := nextExists B x
  have h : FunctionOn r x x := ⟨fun p m => (e _ m).elim,fun p m => (e _ m).elim⟩
  obtain ⟨f,g,j,_⟩ := appendFunction B h l a
  exact ⟨D,f,x,l,g,e,⟨a,k,j⟩,j,fun i m => (e i m).elim⟩

theorem iterNext (h : Iterate r b d x a) (s : Next r x y) (k : d a v) :
    Iterate r b d y v := by
  obtain ⟨D,f,o,l,g,e,⟨w,u,i⟩,p,j⟩ := h
  have eq := B.ext D y (fun z => (l z).trans (s z).symm)
  subst D
  obtain ⟨t,m⟩ := nextExists B y
  obtain ⟨q,hq,vq,old⟩ := appendFunction B g m v
  refine ⟨t,q,o,m,hq,e,⟨w,u,old _ _ i⟩,vq,?_⟩
  intro z r'
  rcases (s z).mp r' with r'|rfl
  · obtain ⟨j',b',c',h₁,h₂,h₃,h₄⟩ := j _ r'
    exact ⟨j',b',c',h₁,old _ _ h₂,old _ _ h₃,h₄⟩
  exact ⟨y,a,v,s,old _ _ p,vq,k⟩

theorem iterTotal (ind : InductiveSet r t) (init : Seed r b) (op : Operation r d)
    (n : Natural r x) : ∃ y, Natural r y ∧ Iterate r b d x y := by
  let Q := fun x => ∃ y, Natural r y ∧ Iterate r b d x y
  have f : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    exact .both (natDef .top) (iterDef init.pure op.pure (.wk .root) .top)
  refine natInduct B ind f ?_ ?_ n
  · intro z e
    obtain ⟨a,u,k⟩ := init.total
    exact ⟨a,u,iterStart B e k⟩
  rintro u _ ⟨a,j,h⟩ v m
  obtain ⟨w,e,d'⟩ := op.total _ j
  exact ⟨w,e,iterNext B h m d'⟩

#print axioms iterTotal
end LTF.CHOICE.Arithmetic
