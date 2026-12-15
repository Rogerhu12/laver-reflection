import LTF.CHOICE.Scope
import LTF.CHOICE.Recursion

/-! Canonical check names are computed in the ground. The graph of
the operation is itself a pure predicate of the two ground objects. -/
namespace LTF.CHOICE.Poset
open G
variable {X : Type} {r : X → X → Prop} (P : Poset r) (B : Base r)

def CheckEntry (x f u : X) :=
  ∃ a b p, r a x ∧ Reads r f a b ∧ r p P.base ∧ OP r b p u

def CheckStep (x f y : X) :=
  ∀ u, r u y ↔ P.CheckEntry x f u

theorem entryPure {Γ : Type} [Scope X Γ] {x f u : Γ → X} (hx : SlotVar id x) (hf : SlotVar id f) (hu : SlotVar id u) :
    TypedPure r id (fun e => P.CheckEntry (x e) (f e) (u e)) := by
  unfold CheckEntry
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hx))))
    (.both (TypedPure.reads (.wk (.wk (.wk hf))) (.wk (.wk .top)) (.wk .top))
      (.both (.mem .top (.param P.base))
        (TypedPure.op (.wk .top) .top (.wk (.wk (.wk hu))))))

theorem checkPure : Formula₃ r P.CheckStep := by
  intro Γ instScope x f y hx hf hy
  unfold CheckStep
  apply TypedPure.all
  exact .iff' (.mem .top (.wk hy)) (P.entryPure (.wk hx) (.wk hf) .top)

include B in
theorem checkRule : Recursion.Rule r P.CheckStep := by
  refine ⟨P.checkPure,?_,?_,?_⟩
  · intro x f g y k d u
    rw [d]
    constructor
    · rintro ⟨a,b,p,m,i,h,o⟩
      exact ⟨a,b,p,m,(k a m b).mp i,h,o⟩
    rintro ⟨a,b,p,m,i,h,o⟩
    exact ⟨a,b,p,m,(k a m b).mpr i,h,o⟩
  · intro x f y z d e
    exact B.ext _ _ fun u => (d u).trans (e u).symm
  intro x f _
  obtain ⟨t,k,l,c⟩ := B.rows.common f P.base
  obtain ⟨box,h⟩ := B.rows.box t
  obtain ⟨z,v⟩ := B.sep _ (P.entryPure (.param x) (.param f) .root) box
  refine ⟨z,fun u => (v u).trans ⟨And.right,?_⟩⟩
  intro e
  obtain ⟨a,b,p,m,i,hp,o⟩ := e
  have hb : r b t := by
    obtain ⟨q,j,w,s,_,d,g⟩ := i
    exact c _ (c _ (c _ k _ j) _ ((g s).mpr (.inr rfl))) _ ((d b).mpr (.inr rfl))
  obtain ⟨v',g,b'⟩ := h b p hb (c _ l _ hp)
  rw [B.pairEq o b']
  exact ⟨g,a,b,p,m,i,hp,b'⟩

noncomputable def checkName (x : X) := Classical.choose
  (Recursion.recursion B (P.checkRule B) x)

theorem checkValue (x : X) : Recursion.Computes r P.CheckStep x (P.checkName B x) :=
  Classical.choose_spec (Recursion.recursion B (P.checkRule B) x)

theorem checkDef : Binary r (fun x y => P.checkName B x = y) := by
  have h (x y : X) : P.checkName B x = y ↔ Recursion.Computes r P.CheckStep x y :=
    ⟨fun e => e ▸ P.checkValue B x,fun g => Recursion.unique B (P.checkRule B) (P.checkValue B x) g⟩
  intro Γ instScope x y hx hy
  simp only [h]
  exact Recursion.computesPure (P.checkRule B) hx hy

theorem checkRead (x b p : X) :
    Reads r (P.checkName B x) b p ↔ r p P.base ∧ ∃ a, r a x ∧ P.checkName B a = b := by
  obtain ⟨f,h,m⟩ := P.checkValue B x
  obtain ⟨l,d⟩ := h _ _ m
  have value {a v} (e : Reads r f a v) : P.checkName B a = v :=
    Recursion.unique B (P.checkRule B) (P.checkValue B a) ⟨f,h,e⟩
  constructor
  · rintro ⟨u,k,o⟩
    obtain ⟨a,v,q,i,j,g,w⟩ := (d u).mp k
    obtain ⟨rfl,rfl⟩ := op_unique o w
    exact ⟨g,a,i,value j⟩
  rintro ⟨g,a,i,rfl⟩
  obtain ⟨v,j⟩ := l a i
  obtain ⟨u,o⟩ := B.rows.op v p
  rw [value j]
  exact ⟨u,(d _).mpr ⟨a,v,p,i,j,g,o⟩,o⟩

#print axioms checkRead
end LTF.CHOICE.Poset
