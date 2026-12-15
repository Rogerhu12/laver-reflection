import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseTraceEq

/-! Internal name induction compares two readings of one family of
names.  Neither reading has to be externally well founded. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {inc : X → Y} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} {F : Y}

def Reading (P : LTF.CHOICE.Poset r) (H : P.Cond → Prop)
    (s : Y → Y → Prop) (f : X → Y) :=
  ∀ z x, s z (f x) ↔ ∃ a, ∃ p : P.Cond, H p ∧ Reads r x a p.val ∧ f a = z

theorem reading (I : Initial r s inc) (D : Base s) (g : FilterSet P H s inc F) :
    Reading P H s (fun x => val D F (inc x)) := by
  intro z x
  apply (valEntry D F (inc x) z).trans
  constructor
  · rintro ⟨a,p,e,m,h⟩
    obtain ⟨u,b,rfl,rfl,k⟩ := oldEntry I e
    obtain ⟨q,hq,eq⟩ := (g _).mp m
    rw [← I.inject _ _ eq] at k
    exact ⟨u,q,hq,k,h⟩
  rintro ⟨a,p,hp,e,h⟩
  exact ⟨inc a,inc p.val,I.read_up e,(g _).mpr ⟨p,hp,rfl⟩,h⟩

theorem Reading.send {f : X → Y} {j : X → Z}
    (a : Reading P H s f) (b : Reading P H t j)
    (ext : ∀ u v, (∀ z, t z u ↔ t z v) → u = v) {x y : X}
    (ih : ∀ u v p q, Reads r x u p → Reads r y v q → f u = f v → j u = j v)
    (eq : f x = f y) : j x = j y := by
  apply ext
  intro z
  constructor
  · intro m
    obtain ⟨u,p,hp,e,rfl⟩ := (b z x).mp m
    have k := (a _ x).mpr ⟨u,p,hp,e,rfl⟩
    rw [eq] at k
    obtain ⟨v,q,hq,l,g⟩ := (a _ y).mp k
    exact (b _ y).mpr ⟨v,q,hq,l,(ih u v _ _ e l g.symm).symm⟩
  intro m
  obtain ⟨v,q,hq,l,rfl⟩ := (b z y).mp m
  have k := (a _ y).mpr ⟨v,q,hq,l,rfl⟩
  rw [← eq] at k
  obtain ⟨u,p,hp,e,g⟩ := (a _ x).mp k
  exact (b _ x).mpr ⟨u,p,hp,e,ih u v _ _ e l g⟩

theorem valueEq (D : Base s) (F : Y) :
    Formula s (fun a b => val D F a = val D F b) := by
  have h (a b : Y) : val D F a = val D F b ↔
      ∃ z, Value s F a z ∧ Value s F b z := by
    constructor
    · intro e
      exact ⟨_,valSpec D F a,e.symm ▸ valSpec D F b⟩
    rintro ⟨z,l,m⟩
    exact ((valSpec D F a).unique D l).trans ((valSpec D F b).unique D m).symm
  simp only [h]
  intro Γ instScope a b ha hb
  apply TypedPure.ex
  exact .both (valueFormula s F (.wk ha) .top) (valueFormula s F (.wk hb) .top)

theorem compare (C : P.Context H) (I : Initial r s inc) (D : Base s)
    (g : FilterSet P H s inc F) (x y : X) :
    C.eval x = C.eval y ↔ val D F (inc x) = val D F (inc y) := by
  obtain ⟨U,mx,my,cl⟩ := C.rows.common x y
  obtain ⟨R,dp,h⟩ := traceEq C I g U
  let A := fun a => ∀ b, r b U → (C.eval a = C.eval b ↔ val D F (inc a) = val D F (inc b))
  let V := fun a => ∀ b, s b (inc U) → (R a b ↔ val D F a = val D F b)
  have pureV : Unary s V := by
    intro Γ instScope a ha
    unfold V
    apply TypedPure.all
    exact .imp (.mem .top (.param (inc U))) (.iff' (dp (.wk ha) .top) (valueEq D F (.wk ha) .top))
  have trace : ∀ a, r a U → (V (inc a) ↔ A a) := by
    intro a ma
    constructor
    · intro v b mb
      exact (h a b ma mb).symm.trans (v _ ((I.edge _ _).mp mb))
    intro k z mz
    obtain ⟨b,mb,rfl⟩ := (initialTrace I U z).mp mz
    exact (h a b ma mb).trans (k b mb)
  suffices A x from this y my
  refine nameInduction I D cl pureV trace ?_ x mx
  intro a _ ih b mb
  have orig : Reading P H C.mem C.eval := C.entries
  have target := reading I D g
  constructor
  · exact orig.send target D.ext (x := a) (y := b)
      (fun u v p _ e l => (ih u p e v (closedSubname cl mb l)).mp)
  exact target.send orig (fun _ _ => C.extensional) (x := a) (y := b)
    (fun u v p _ e l => (ih u p e v (closedSubname cl mb l)).mpr)

#print axioms compare
end LTF.CHOICE.Collapse.Valuation
