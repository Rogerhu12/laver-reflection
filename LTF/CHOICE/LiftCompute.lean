import LTF.CHOICE.Scope
import LTF.CHOICE.LiftPolicy

/-! Exact equations for the carrier and comparison graph computed by
one step of set recursion. The output is a single ordered pair. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable (D : Policy P)

def Policy.Result (i f a b : X) :=
  (∀ x, r x a ↔ D.Good i f x) ∧
  (∀ z, r z b → ∃ x y, OP r x y z) ∧
  ∀ x y, Reads r b x y ↔ r x a ∧ r y a ∧ D.Le i f x y

def Policy.Compute (i f z : X) :=
  ∃ a b, OP r a b z ∧ D.Result i f a b

theorem Policy.resultFormula : Four r D.Result := by
  intro Δ instScope i f a b hi hf ha hb
  unfold Result
  apply TypedPure.both
  · apply TypedPure.all
    exact .iff' (.mem .top (.wk ha)) (D.goodFormula (.wk hi) (.wk hf) .top)
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk hb))
    apply TypedPure.ex
    apply TypedPure.ex
    exact TypedPure.op (.wk .top) .top (.wk (.wk .top))
  apply TypedPure.all
  apply TypedPure.all
  have l := SlotVar.wk (SlotVar.wk ha)
  exact .iff' (TypedPure.reads (.wk (.wk hb)) (.wk .top) .top)
    (.both (.mem (.wk .top) l) (.both (.mem .top l)
      (D.leFormula (.wk (.wk hi)) (.wk (.wk hf)) (.wk .top) .top)))

theorem Policy.computeFormula : Formula₃ r D.Compute := by
  intro Δ instScope i f z hi hf hz
  unfold Compute
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk .top) .top (.wk (.wk hz)))
    (D.resultFormula (.wk (.wk hi)) (.wk (.wk hf)) (.wk .top) .top)

theorem Policy.existsResult (S : Sets r) (i f : X) : ∃ a b, D.Result i f a b := by
  obtain ⟨u,bnd⟩ := D.bound f
  have dp : Formula r (fun j n => r j i ∧ D.names f j n) := by
    intro Δ instScope j n hj hn
    exact .both (.mem hj (.param i)) (D.pureNames (.param f) hj hn)
  obtain ⟨v,_,lv⟩ := S.pack (P := fun j n => r j i ∧ D.names f j n) dp D.tail u
  obtain ⟨a,la⟩ := Stock.carrier S P D.tail D.direct v
  have good (x : X) : r x a ↔ D.Good i f x := by
    apply (la x).trans
    constructor
    · exact fun h => ⟨h.1,h.2.1,fun j n l k => ((lv _ _).mp (h.2.2 j n l k)).2.2⟩
    intro h
    exact ⟨h.1,h.2.1,fun j n l k => (lv _ _).mpr
      ⟨l,bnd j n l (h.2.2 j n l k).2,h.2.2 j n l k⟩⟩
  have e : Formula r (D.Le i f) := by
    intro Δ instScope x y hx hy
    exact D.leFormula (.param i) (.param f) hx hy
  obtain ⟨b,m,k⟩ := S.pack e a a
  refine ⟨a,b,good,?_,k⟩
  intro z h
  obtain ⟨x,y,_,o⟩ := m _ h
  exact ⟨x,y,o⟩

theorem Policy.congr (s : Recursion.SameAt r i f g)
    (h : D.Compute i f z) : D.Compute i g z := by
  obtain ⟨a,b,o,j,k,l⟩ := h
  exact ⟨a,b,o,fun x => (j x).trans (D.goodCongr s x),k,
    fun x y => (l x y).trans (and_congr_right fun _ =>
      and_congr_right fun _ => D.leCongr s x y)⟩

private theorem graphSubset (S : Sets r)
    (pairs : ∀ z, r z b → ∃ x y, OP r x y z)
    (h : ∀ x y, Reads r b x y → Reads r c x y) (z : X) (m : r z b) : r z c := by
  obtain ⟨x,y,o⟩ := pairs z m
  obtain ⟨w,k,q⟩ := h x y ⟨z,m,o⟩
  rwa [S.pairEq o q]

theorem Policy.unique (S : Sets r) (h : D.Compute i f y) (k : D.Compute i f z) : y = z := by
  obtain ⟨a,b,o,m,l,q⟩ := h
  obtain ⟨a',b',o',m',l',q'⟩ := k
  have ha := S.ext a a' (fun x => (m x).trans (m' x).symm)
  subst a'
  have eq (x y : X) := (q x y).trans (q' x y).symm
  have hb := S.ext b b' fun w => ⟨graphSubset S l (fun x y => (eq x y).mp) w,
    graphSubset S l' (fun x y => (eq x y).mpr) w⟩
  subst b'
  exact S.pairEq o o'

theorem Policy.rule (S : Sets r) : Recursion.Rule r D.Compute := by
  refine ⟨D.computeFormula,fun s h => D.congr s h,fun h k => D.unique S h k,?_⟩
  intro i f _
  obtain ⟨a,b,h⟩ := D.existsResult S i f
  obtain ⟨z,o⟩ := S.rows.op a b
  exact ⟨z,a,b,o,h⟩

#print axioms Policy.rule
end LTF.CHOICE.Lift.Iteration
