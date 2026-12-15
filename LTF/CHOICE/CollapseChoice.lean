import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRecursion

/-! Selection is performed in a well-order belonging to the model.
Only internal subsets are tested for least elements. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {d K W f t x : X}

structure WellOrdered (r : X → X → Prop) (K W : X) : Prop where
  compare : ∀ x y, r x K → r y K → x = y ∨ Reads r W x y ∨ Reads r W y x
  least : ∀ s, (∀ x, r x s → r x K) → (∃ x, r x s) →
    ∃ x, r x s ∧ ∀ y, r y s → ¬ Reads r W y x

def Select (r : X → X → Prop) (K W : X) (R : X → X → Prop) (t x : X) :=
  r x K ∧ R t x ∧ ∀ y, r y K → R t y → ¬ Reads r W y x

theorem selectFormula (dp : Formula r R) (K W : X) : Formula r (Select r K W R) := by
  intro Γ instScope t x ht hx
  unfold Select
  apply TypedPure.both (.mem hx (.param K))
  apply TypedPure.both (dp ht hx)
  apply TypedPure.all
  exact .imp (.mem .top (.param K)) (.imp (dp (.wk ht) .top)
    (.neg (TypedPure.reads (.param W) .top (.wk hx))))

theorem WellOrdered.det (o : WellOrdered r K W) (R : X → X → Prop) :
    Determinate (Select r K W R) := by
  intro t x y hx hy
  rcases o.compare x y hx.1 hy.1 with e|p|p
  · exact e
  · exact (hy.2.2 x hx.1 hx.2.1 p).elim
  exact (hx.2.2 y hy.1 hy.2.1 p).elim

theorem WellOrdered.pick (o : WellOrdered r K W) (S : Sets r) (dp : Formula r R)
    (ok : ∃ x, r x K ∧ R t x) : ∃ x, r x K ∧ Select r K W R t x := by
  obtain ⟨s,h⟩ := S.sep (R t) (dp (.param t) .root) K
  obtain ⟨u,hu⟩ := ok
  obtain ⟨x,m,k⟩ := o.least s (fun y e => ((h y).mp e).1) ⟨u,(h u).mpr hu⟩
  obtain ⟨mx,rx⟩ := (h x).mp m
  exact ⟨x,mx,mx,rx,fun y my ry => k y ((h y).mpr ⟨my,ry⟩)⟩

def Serial (r : X → X → Prop) (d K : X) (R : X → X → Prop) :=
  ∀ i, r i d → ∀ t, MapsTo r t i K → ∃ x, r x K ∧ R t x

def Solution (r : X → X → Prop) (d K : X) (R : X → X → Prop) (f : X) :=
  MapsTo r f d K ∧ Follows r R f

/-- In the set-coded version the rule is itself one set of pairs. -/
def DC (r : X → X → Prop) (d : X) :=
  ∀ K A, Serial r d K (Reads r A) → ∃ f, Solution r d K (Reads r A) f

theorem WellOrdered.solve (o : WellOrdered r K W) (S : Sets r) (ord : Ordinal r d)
    (dp : Formula r R) (serial : Serial r d K R) : ∃ f, Solution r d K R f := by
  obtain ⟨f,run,m|⟨i,mi,m,stop⟩⟩ :=
    S.recursion ord (selectFormula dp K W) (o.det R) K
  · refine ⟨f,m,?_⟩
    intro j x hit
    obtain ⟨t,h,q⟩ := run j x hit
    exact ⟨t,h,q.2.1⟩
  obtain ⟨x,hx,q⟩ := o.pick S dp (serial i mi f m)
  exact (stop x hx q).elim

theorem readFormula (r : X → X → Prop) (A : X) : Formula r (Reads r A) := by
  intro Γ instScope t x ht hx
  exact TypedPure.reads (.param A) ht hx

theorem WellOrdered.rule (o : WellOrdered r K W) (S : Sets r) (ord : Ordinal r d)
    {A : X} (serial : Serial r d K (Reads r A)) : ∃ f, Solution r d K (Reads r A) f :=
  o.solve S ord (readFormula r A) serial

#print axioms WellOrdered.rule
end LTF.CHOICE.Collapse
