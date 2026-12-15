import LTF.HUGE.Collapse.Pure
import LTF.TOP2.Language

/-! Scoped version of TOP2.LanguagePure for use with object separation. -/
namespace LTF.HUGE.Standard.Collapse.Typed
open LTF.TOP2
open LTF.B.ArithGraph (Doubleton Pair Entry)
open LTF.H6.Atomic (Tagged Node)
open LTF.CHOICE (SlotVar TypedPure Scope)
variable {α β Γ : Type} [Scope α Γ] {r : α → α → Prop} {i : β → α}

theorem pure_doubleton {p x y : Γ → α} (hp : SlotVar i p) (hx : SlotVar i x) (hy : SlotVar i y) :
    TypedPure r i (fun z => Doubleton r (p z) (x z) (y z)) :=
  TypedPure.double hx hy hp

theorem pure_pair {p x y : Γ → α} (hp : SlotVar i p) (hx : SlotVar i x) (hy : SlotVar i y) :
    TypedPure r i (fun z => Pair r (p z) (x z) (y z)) :=
  TypedPure.op hx hy hp

theorem pure_entry {s x y : Γ → α} (hs : SlotVar i s) (hx : SlotVar i x) (hy : SlotVar i y) :
    TypedPure r i (fun z => Entry r (s z) (x z) (y z)) :=
  TypedPure.reads hs hx hy

theorem pure_successor {x y : Γ → α} (hx : SlotVar i x) (hy : SlotVar i y) :
    TypedPure r i (fun z => B.IsSucc r (x z) (y z)) := by
  unfold B.IsSucc
  apply TypedPure.all
  exact .iff' (.mem .top (.wk hy)) (.either (.mem .top (.wk hx)) (.eq .top (.wk hx)))

theorem pure_numeral (k : Nat) {x : Γ → α} (hx : SlotVar i x) :
    TypedPure r i (fun z => B.IsNum r k (x z)) := by
  induction k generalizing Γ with
  | zero =>
    change TypedPure r i (fun z => ∀ d, ¬ r d (x z))
    apply TypedPure.all
    exact .neg (.mem .top (.wk hx))
  | succ k ih =>
    change TypedPure r i (fun z => ∃ d, B.IsNum r k d ∧ B.IsSucc r d (x z))
    apply TypedPure.ex
    exact .both (ih .top) (pure_successor .top (.wk hx))

theorem pure_tagged (k : Nat) {p a : Γ → α} (hp : SlotVar i p) (ha : SlotVar i a) :
    TypedPure r i (fun z => Tagged r k (p z) (a z)) := by
  unfold Tagged
  apply TypedPure.ex
  exact .both (pure_numeral k .top) (pure_pair (.wk hp) .top (.wk ha))

theorem pure_node (k : Nat) {p x y : Γ → α} (hp : SlotVar i p) (hx : SlotVar i x) (hy : SlotVar i y) :
    TypedPure r i (fun z => Node r k (p z) (x z) (y z)) := by
  unfold Node
  apply TypedPure.ex
  exact .both (pure_pair .top (.wk hx) (.wk hy)) (pure_tagged k (.wk hp) .top)

theorem pure_generated {n F : Γ → α} (hn : SlotVar i n) (hf : SlotVar i F) :
    TypedPure r i (fun z => Generated r (n z) (F z)) := by
  unfold Generated H6.Atomic.Generated
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hn))))
        (.either (pure_node 0 .top (.wk (.wk .top)) (.wk .top))
          (pure_node 1 .top (.wk (.wk .top)) (.wk .top)))))
      (.mem .top (.wk (.wk (.wk hf))))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk .top) (.wk (.wk hf))) (pure_tagged 2 .top (.wk .top)))
      (.mem .top (.wk (.wk hf)))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hf))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 3 .top (.wk (.wk .top)) (.wk .top))))
      (.mem .top (.wk (.wk (.wk hf))))
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 4 .top (.wk (.wk .top)) (.wk .top))))
      (.mem .top (.wk (.wk (.wk hf))))

theorem pure_language {n F : Γ → α} (hn : SlotVar i n) (hf : SlotVar i F) :
    TypedPure r i (fun z => Language r (n z) (F z)) := by
  unfold Language
  apply TypedPure.both
  · exact pure_generated hn hf
  apply TypedPure.all
  apply TypedPure.imp
  · exact pure_generated (.wk hn) .top
  apply TypedPure.all
  exact .imp (.mem .top (.wk (.wk hf))) (.mem .top (.wk .top))

#print axioms pure_language
end LTF.HUGE.Standard.Collapse.Typed
