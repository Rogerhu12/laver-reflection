import LTF.CHOICE.Scope
import LTF.CHOICE.NaturalAbsolute

/-! Literal recursion graphs occurring in the independent arithmetic
translation. The defining formula imposes no type restriction on the
function's values, so uniqueness and naturality must be proved. -/
namespace LTF.CHOICE.Arithmetic
open G Poset
variable {X : Type} {r : X → X → Prop} {b : X → Prop} {d : X → X → Prop}
  {x y z u v t a f D : X}

def FunctionOn (r : X → X → Prop) (f D : X) :=
  (∀ p, r p f → ∃ i, r i D ∧ ∃ a, OP r i a p) ∧
  (∀ i, r i D → ∃ a, Reads r f i a ∧ ∀ b, Reads r f i b → a = b)

def Iterate (r : X → X → Prop) (b : X → Prop) (d : X → X → Prop) (y z : X) :=
  ∃ D f o, Next r y D ∧ FunctionOn r f D ∧ EmptyAt r o ∧
    (∃ a, b a ∧ Reads r f o a) ∧ Reads r f y z ∧
    (∀ i, r i y → ∃ j u v, Next r i j ∧ Reads r f i u ∧ Reads r f j v ∧ d u v)

def Plus (r : X → X → Prop) (x : X) := Iterate r (fun a => x = a) (Next r)
def Times (r : X → X → Prop) (x : X) := Iterate r (EmptyAt r) (fun a v => Plus r a x v)
def One (r : X → X → Prop) (a : X) := ∃ o, EmptyAt r o ∧ Next r o a
def Power (r : X → X → Prop) (x : X) := Iterate r (One r) (fun a v => Times r a x v)

theorem FunctionOn.dom (h : FunctionOn r f D) (e : Reads r f x y) : r x D := by
  obtain ⟨p,i,k⟩ := e
  obtain ⟨j,m,a,g⟩ := h.1 p i
  rwa [(op_unique k g).1]

theorem FunctionOn.single (h : FunctionOn r f D) (e : Reads r f x y)
    (u : Reads r f x z) : y = z := by
  obtain ⟨_,_,v⟩ := h.2 _ (h.dom e)
  exact (v _ e).symm.trans (v _ u)

theorem functionDef {Γ : Type} [Scope X Γ] {f D : Γ → X} (a : SlotVar id f) (g : SlotVar id D) :
    TypedPure r id (fun e => FunctionOn r (f e) (D e)) := by
  unfold FunctionOn
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk a))
    apply TypedPure.ex
    apply TypedPure.both (.mem .top (.wk (.wk g)))
    apply TypedPure.ex
    exact TypedPure.op (.wk .top) .top (.wk (.wk .top))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk g))
  apply TypedPure.ex
  apply TypedPure.both (TypedPure.reads (.wk (.wk a)) (.wk .top) .top)
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk a))) (.wk (.wk .top)) .top)
    (.eq (.wk .top) .top)

theorem nextDef {Γ : Type} [Scope X Γ] {x y : Γ → X} (i : SlotVar id x) (j : SlotVar id y) :
    TypedPure r id (fun z => Next r (x z) (y z)) := by
  unfold Next
  apply TypedPure.all
  exact .iff' (.mem .top (.wk j)) (.either (.mem .top (.wk i)) (.eq .top (.wk i)))

theorem emptyDef : Unary r (EmptyAt r) := by
  intro Γ instScope x i
  unfold EmptyAt
  apply TypedPure.all
  exact .neg (.mem .top (.wk i))

theorem iterDef (db : Unary r b) (dd : Binary r d) : Binary r (Iterate r b d) := by
  intro Γ instScope y z i j
  unfold Iterate
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both (nextDef (.wk (.wk (.wk i))) (.wk (.wk .top)))
  apply TypedPure.both (functionDef (.wk .top) (.wk (.wk .top)))
  apply TypedPure.both (emptyDef .top)
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (db .top) (TypedPure.reads (.wk (.wk .top)) (.wk .top) .top)
  apply TypedPure.both (TypedPure.reads (.wk .top) (.wk (.wk (.wk i))) (.wk (.wk (.wk j))))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk (.wk (.wk (.wk i)))))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (nextDef (.wk (.wk (.wk .top))) (.wk (.wk .top)))
    (.both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk (.wk .top))) (.wk .top))
      (.both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk .top)) .top) (dd (.wk .top) .top)))

structure Operation (r : X → X → Prop) (d : X → X → Prop) : Prop where
  pure : Binary r d
  total : ∀ a, Natural r a → ∃ b, Natural r b ∧ d a b
  single : ∀ a, Natural r a → ∀ b c, d a b → d a c → b = c

structure Seed (r : X → X → Prop) (b : X → Prop) : Prop where
  pure : Unary r b
  total : ∃ a, Natural r a ∧ b a
  single : ∀ a c, b a → b c → a = c

#print axioms iterDef
end LTF.CHOICE.Arithmetic
