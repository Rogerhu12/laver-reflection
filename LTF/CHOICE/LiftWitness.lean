import LTF.CHOICE.Scope
import LTF.CHOICE.LiftMove

/-! A first-order witness for the quotient relation. Its definition
uses the graph of the projection but no graph for prefix replacement. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}

def Witness (P L : Poset r) (cut s x y : X) :=
  (∃ a, Reads r cut x a ∧ Reads r P.graph s a) ∧
  (∃ b, Reads r cut y b ∧ Reads r P.graph s b) ∧
  ∀ t, r t L.base → Reads r L.graph t x →
    ∀ z, Reads r cut t z → Reads r P.graph z s → Reads r L.graph t y

theorem witnessFormula (P L : Poset r) (cut : X) :
    Formula₃ r (Witness P L cut) := by
  intro Γ instScope s x y hs hx hy
  unfold Witness
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (TypedPure.reads (.param cut) (.wk hx) .top) (TypedPure.reads (.param P.graph) (.wk hs) .top)
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (TypedPure.reads (.param cut) (.wk hy) .top) (TypedPure.reads (.param P.graph) (.wk hs) .top)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.param L.base))
  apply TypedPure.imp (TypedPure.reads (.param L.graph) .top (.wk hx))
  apply TypedPure.all
  exact .imp (TypedPure.reads (.param cut) (.wk .top) .top)
    (.imp (TypedPure.reads (.param P.graph) .top (.wk (.wk hs)))
      (TypedPure.reads (.param L.graph) (.wk .top) (.wk (.wk hy))))

theorem witnessIff (e : Stored π cut) (s : P.Cond) (x y : L.Cond) :
    Witness P L cut s.val x.val y.val ↔
    P.order.le s (π.down x) ∧ P.order.le s (π.down y) ∧ L.order.le (π.splice x s) y := by
  constructor
  · rintro ⟨⟨a,m,l⟩,⟨b,n,k⟩,d⟩
    rw [← (e x a).mp m] at l
    rw [← (e y b).mp n] at k
    refine ⟨l,k,d _ (π.splice x s).property (π.strengthen l) _ ((e _ _).mpr rfl) ?_⟩
    rw [π.cut l]
    exact P.order.refl _
  rintro ⟨l,k,m⟩
  refine ⟨⟨_,(e x _).mpr rfl,l⟩,⟨_,(e y _).mpr rfl,k⟩,?_⟩
  intro t mt h z a b
  rw [← (e ⟨t,mt⟩ z).mp a] at b
  exact L.order.trans (π.glb (t := ⟨t,mt⟩) l h b) m

theorem quotientGraph (e : Stored π cut) (C : P.Context H) (S : Base r) :
    ∃ f, ∀ x y : L.Cond, Reads C.mem f (C.check S x.val) (C.check S y.val) ↔
      π.Quot H x y := by
  let R := fun s a b => ∃ x y, r x L.base ∧ r y L.base ∧
    P.checkName S x = a ∧ P.checkName S y = b ∧ Witness P L cut s x y
  have dp : Formula₃ r R := by
    intro Γ instScope s a b hs ha hb
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param L.base)) (.both (.mem .top (.param L.base))
      (.both (P.checkDef S (.wk .top) (.wk (.wk ha))) (.both (P.checkDef S .top (.wk (.wk hb)))
        (witnessFormula P L cut (.wk (.wk hs)) (.wk .top) .top))))
  obtain ⟨t,h,_⟩ := checkBound S P L.base L.base
  have bound (s a b : X) (k : R s a b) : r a t ∧ r b t := by
    obtain ⟨x,y,l,m,rfl,rfl,_⟩ := k
    exact ⟨h x l,h y m⟩
  obtain ⟨f,g⟩ := relationName C S.toSets dp t bound
  refine ⟨f,?_⟩
  intro x y
  rw [g]
  constructor
  · rintro ⟨s,hs,_,_,⟨a,b,_,_,rfl,rfl,w⟩,m,n⟩
    rw [C.checkInject S a x.val m,C.checkInject S b y.val n] at w
    exact ⟨s,hs,(witnessIff e s x y).mp w⟩
  rintro ⟨s,hs,w⟩
  exact ⟨s,hs,_,_,⟨x.val,y.val,x.property,y.property,rfl,rfl,
    (witnessIff e s x y).mpr w⟩,rfl,rfl⟩

#print axioms quotientGraph
end LTF.CHOICE.Lift
