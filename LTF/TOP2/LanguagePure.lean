import LTF.TOP2.LanguageRows
import LTF.G.Predicates

/-!
# First-order predicates for the internal coding

The argument order here follows the templates of B. The pair and
entry rules use the existing G proofs about exactly the same rows.
Arbitrary parameter maps are allowed, including the identity map used
in first-order comprehension.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Doubleton Pair Entry)
open LTF.H6.Atomic (Tagged Node)
open LTF.G (Var Pure)
variable {α β Γ : Type} {r : α → α → Prop} {i : β → α}

theorem pure_doubleton {p x y : Γ → α} (hp : Var i p) (hx : Var i x) (hy : Var i y) :
    Pure r i (fun z => Doubleton r (p z) (x z) (y z)) :=
  Pure.double hx hy hp

theorem pure_pair {p x y : Γ → α} (hp : Var i p) (hx : Var i x) (hy : Var i y) :
    Pure r i (fun z => Pair r (p z) (x z) (y z)) :=
  Pure.op hx hy hp

theorem pure_entry {s x y : Γ → α} (hs : Var i s) (hx : Var i x) (hy : Var i y) :
    Pure r i (fun z => Entry r (s z) (x z) (y z)) :=
  Pure.reads hs hx hy

theorem pure_successor {x y : Γ → α} (hx : Var i x) (hy : Var i y) :
    Pure r i (fun z => B.IsSucc r (x z) (y z)) := by
  unfold B.IsSucc
  apply Pure.all
  exact .iff' (.mem .top (.wk hy)) (.either (.mem .top (.wk hx)) (.eq .top (.wk hx)))

theorem pure_numeral (k : Nat) {x : Γ → α} (hx : Var i x) :
    Pure r i (fun z => B.IsNum r k (x z)) := by
  induction k generalizing Γ with
  | zero =>
    change Pure r i (fun z => ∀ d, ¬ r d (x z))
    apply Pure.all
    exact .neg (.mem .top (.wk hx))
  | succ k ih =>
    change Pure r i (fun z => ∃ d, B.IsNum r k d ∧ B.IsSucc r d (x z))
    apply Pure.ex
    exact .both (ih .top) (pure_successor .top (.wk hx))

theorem pure_tagged (k : Nat) {p a : Γ → α} (hp : Var i p) (ha : Var i a) :
    Pure r i (fun z => Tagged r k (p z) (a z)) := by
  unfold Tagged
  apply Pure.ex
  exact .both (pure_numeral k .top) (pure_pair (.wk hp) .top (.wk ha))

theorem pure_node (k : Nat) {p x y : Γ → α} (hp : Var i p) (hx : Var i x) (hy : Var i y) :
    Pure r i (fun z => Node r k (p z) (x z) (y z)) := by
  unfold Node
  apply Pure.ex
  exact .both (pure_pair .top (.wk hx) (.wk hy)) (pure_tagged k (.wk hp) .top)

theorem pure_generated {n F : Γ → α} (hn : Var i n) (hf : Var i F) :
    Pure r i (fun z => Generated r (n z) (F z)) := by
  unfold Generated H6.Atomic.Generated
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hn))))
        (.either (pure_node 0 .top (.wk (.wk .top)) (.wk .top))
          (pure_node 1 .top (.wk (.wk .top)) (.wk .top)))))
      (.mem .top (.wk (.wk (.wk hf))))
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk .top) (.wk (.wk hf))) (pure_tagged 2 .top (.wk .top)))
      (.mem .top (.wk (.wk hf)))
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hf))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 3 .top (.wk (.wk .top)) (.wk .top))))
      (.mem .top (.wk (.wk (.wk hf))))
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 4 .top (.wk (.wk .top)) (.wk .top))))
      (.mem .top (.wk (.wk (.wk hf))))

theorem pure_language {n F : Γ → α} (hn : Var i n) (hf : Var i F) :
    Pure r i (fun z => Language r (n z) (F z)) := by
  unfold Language
  apply Pure.both
  · exact pure_generated hn hf
  apply Pure.all
  apply Pure.imp
  · exact pure_generated (.wk hn) .top
  apply Pure.all
  exact .imp (.mem .top (.wk (.wk hf))) (.mem .top (.wk .top))

theorem languageOfComprehension {n C : α} (closed : Generated r n C)
    (cut : G.Comprehension r) : ∃ F, Language r n F := by
  apply languageOfRow closed
  apply cut (fun p => ∀ G, Generated r n G → r p G)
  apply Pure.all
  exact .imp (pure_generated (.param n) .top) (.mem (.wk .root) .top)

#print axioms pure_language
#print axioms languageOfComprehension
end LTF.TOP2
