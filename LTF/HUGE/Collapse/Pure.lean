import LTF.CHOICE.Scope
import LTF.G.Ranks
import LTF.CHOICE.TapeOrdinals
import LTF.HUGE.Collapse.Filter

/-! The quantifiers over environments below allow the same formula under
additional binders. The only variables are projections and actual parameters. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

abbrev Var {Γ : Type} [Scope X Γ] (p : Γ → X) := SlotVar (id : X → X) p
abbrev PureAt (r : X → X → Prop) {Γ : Type} [Scope X Γ] (P : Γ → Prop) :=
  TypedPure r id P

def D1 (r : X → X → Prop) (P : X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {p : Γ → X}, Var p → PureAt r (fun z => P (p z))

def D2 (r : X → X → Prop) (P : X → X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {p q : Γ → X}, Var p → Var q →
    PureAt r (fun z => P (p z) (q z))

def D3 (r : X → X → Prop) (P : X → X → X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {p q b : Γ → X}, Var p → Var q → Var b →
    PureAt r (fun z => P (p z) (q z) (b z))

def D4 (r : X → X → Prop) (P : X → X → X → X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {p q b c : Γ → X}, Var p → Var q → Var b → Var c →
    PureAt r (fun z => P (p z) (q z) (b z) (c z))

section
variable {Γ : Type} [Scope X Γ] {A B C : Γ → X}
theorem par (a : X) : Var (fun _ : Γ => a) := SlotVar.param (i := id) a

theorem pSub (a : Var A) (b : Var B) : PureAt r (fun z => Sub r (A z) (B z)) :=
  Base.subPure a b

theorem pNext (a : Var A) (b : Var B) : PureAt r (fun z => Next r (A z) (B z)) :=
  by
    unfold Next
    apply TypedPure.all
    exact .iff' (.mem .top (.wk b)) (.either (.mem .top (.wk a)) (.eq .top (.wk a)))

theorem pEmpty (a : Var A) : PureAt r (fun z => EmptyAt r (A z)) :=
  by
    unfold EmptyAt
    apply TypedPure.all
    exact .neg (.mem .top (.wk a))

theorem pClosed (a : Var A) : PureAt r (fun z => Closed r (A z)) :=
  Base.closedPure a

theorem pOrd (a : Var A) : PureAt r (fun z => Ordinal r (A z)) :=
  Base.ordinalPure a

theorem pMap (f : Var A) (a : Var B) (b : Var C) :
    PureAt r (fun z => MapsTo r (A z) (B z) (C z)) := by
  unfold MapsTo
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp
    · exact .mem .top (.wk f)
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.wk (.wk (.wk a))))
      (.op (.wk .top) .top (.wk (.wk .top)))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp
    · exact .mem .top (.wk a)
    apply TypedPure.ex
    apply TypedPure.both (TypedPure.reads (.wk (.wk f)) (.wk .top) .top)
    apply TypedPure.all
    exact .imp (.reads (.wk (.wk (.wk f))) (.wk (.wk .top)) .top)
      (.eq .top (.wk .top))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.reads (.wk (.wk f)) (.wk .top) .top) (.mem .top (.wk (.wk b)))
end

theorem D1.one {P : X → Prop} (h : D1 r P) : TypedPure r id P := h .root

theorem D2.left {P : X → X → Prop} (h : D2 r P) (a : X) : D1 r (P a) :=
  fun v => h (par a) v

theorem D2.right {P : X → X → Prop} (h : D2 r P) (a : X) : D1 r (fun x => P x a) :=
  fun v => h v (par a)

theorem D3.left {P : X → X → X → Prop} (h : D3 r P) (a : X) : D2 r (P a) :=
  fun v w => h (par a) v w

theorem D2.event {P : X → X → Prop} (p : D2 r P) (U : X) :
    D1 r (fun i => Large r U (P i)) := by
  intro Γ sc f v
  unfold Large
  apply TypedPure.ex
  apply TypedPure.both
  · exact .mem .top (par U)
  apply TypedPure.all
  exact .imp (.mem .top (.wk .top)) (p (.wk (.wk v)) .top)

theorem D3.event {P : X → X → X → Prop} (p : D3 r P) (U : X) :
    D2 r (fun a b => Large r U (P a b)) := by
  intro Γ sc f g v w
  unfold Large
  apply TypedPure.ex
  apply TypedPure.both
  · exact .mem .top (par U)
  apply TypedPure.all
  exact .imp (.mem .top (.wk .top)) (p (.wk (.wk v)) (.wk (.wk w)) .top)

#print axioms pMap
#print axioms D2.event
end LTF.HUGE.Standard.Collapse
