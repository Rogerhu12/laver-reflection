import LTF.TOP2.Table
import LTF.TOP2.LanguagePure

/-!
# First-order definitions of graph assignments and satisfaction

These proofs use the same parameter map throughout. In particular, a
parameter fixed by an embedding can remain a parameter even under the
quantifier over *all* assignments agreeing away from a variable.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps FunctionOn)
open LTF.G (Var Pure)
variable {α β Γ : Type} {r : α → α → Prop} {i : β → α}

theorem pure_functionOn {s n : Γ → α} (hs : Var i s) (hn : Var i n) :
    Pure r i (fun z => FunctionOn r (s z) (n z)) := by
  unfold FunctionOn
  apply Pure.both
  · apply Pure.all
    apply Pure.imp
    · exact .mem .top (.wk hs)
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.wk (.wk (.wk hn))))
      (pure_pair (.wk (.wk .top)) (.wk .top) .top)
  · apply Pure.all
    apply Pure.imp
    · exact .mem .top (.wk hn)
    apply Pure.ex
    apply Pure.both
    · exact pure_entry (.wk (.wk hs)) (.wk .top) .top
    apply Pure.all
    exact .imp (pure_entry (.wk (.wk (.wk hs))) (.wk (.wk .top)) .top)
      (.eq (.wk .top) .top)

theorem pure_maps {s n V : Γ → α} (hs : Var i s) (hn : Var i n) (hv : Var i V) :
    Pure r i (fun z => Maps r (s z) (n z) (V z)) := by
  unfold Maps
  apply Pure.both
  · exact pure_functionOn hs hn
  apply Pure.all
  apply Pure.all
  exact .imp (pure_entry (.wk (.wk hs)) (.wk .top) .top) (.mem .top (.wk (.wk hv)))

theorem pure_agreesOff {j s t : Γ → α} (hj : Var i j) (hs : Var i s) (ht : Var i t) :
    Pure r i (fun z => AgreesOff r (j z) (s z) (t z)) := by
  unfold AgreesOff
  apply Pure.all
  apply Pure.all
  exact .imp (.both (.neg (.eq (.wk .top) (.wk (.wk hj))))
    (pure_entry (.wk (.wk hs)) (.wk .top) .top))
    (pure_entry (.wk (.wk ht)) (.wk .top) .top)

theorem pure_allValue {n V S s j a : Γ → α} (hn : Var i n) (hv : Var i V)
    (ht : Var i S) (hs : Var i s) (hj : Var i j) (ha : Var i a) :
    Pure r i (fun z => AllValue r (n z) (V z) (S z) (s z) (j z) (a z)) := by
  unfold AllValue
  apply Pure.all
  exact .imp (.both (pure_maps .top (.wk hn) (.wk hv))
    (pure_agreesOff (.wk hj) (.wk hs) .top)) (pure_entry (.wk ht) (.wk ha) .top)

theorem pure_tableDomain {n V F S : Γ → α}
    (hn : Var i n) (hv : Var i V) (hf : Var i F) (ht : Var i S) :
    Pure r i (fun z => TableDomain r (n z) (V z) (F z) (S z)) := by
  unfold TableDomain
  apply Pure.all
  apply Pure.imp
  · exact .mem .top (.wk ht)
  apply Pure.ex
  apply Pure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hf))))
    (.both (pure_maps .top (.wk (.wk (.wk hn))) (.wk (.wk (.wk hv))))
      (pure_pair (.wk (.wk .top)) (.wk .top) .top))

private theorem pure_atomRule (k : Nat) (P : α → α → Prop)
    (hp : ∀ {Δ : Type} {x y : Δ → α}, Var i x → Var i y →
      Pure r i (fun z => P (x z) (y z)))
    {n S s : Γ → α} (hn : Var i n) (ht : Var i S) (hs : Var i s) :
    Pure r i (fun z => H6.Atomic.Rule r k P (n z) (S z) (s z)) := by
  unfold H6.Atomic.Rule
  apply Pure.all
  apply Pure.all
  apply Pure.all
  apply Pure.imp
  · exact .both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hn))))
        (pure_node k .top (.wk (.wk .top)) (.wk .top)))
  apply Pure.iff'
  · exact pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs)))
  apply Pure.ex
  apply Pure.ex
  exact .both (pure_entry (.wk (.wk (.wk (.wk (.wk hs)))))
      (.wk (.wk (.wk (.wk .top)))) (.wk .top))
    (.both (pure_entry (.wk (.wk (.wk (.wk (.wk hs))))) (.wk (.wk (.wk .top))) .top)
      (hp (.wk .top) .top))

theorem pure_rulesAt {n V F S s : Γ → α}
    (hn : Var i n) (hv : Var i V) (hf : Var i F) (ht : Var i S) (hs : Var i s) :
    Pure r i (fun z => RulesAt r (n z) (V z) (F z) (S z) (s z)) := by
  unfold RulesAt
  apply Pure.both
  · exact pure_atomRule 0 Eq (fun x y => .eq x y) hn ht hs
  apply Pure.both
  · exact pure_atomRule 1 r (fun x y => .mem x y) hn ht hs
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk .top) (.wk (.wk hf))) (pure_tagged 2 .top (.wk .top)))
      (.iff' (pure_entry (.wk (.wk ht)) .top (.wk (.wk hs)))
        (.neg (pure_entry (.wk (.wk ht)) (.wk .top) (.wk (.wk hs)))))
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hf))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 3 .top (.wk (.wk .top)) (.wk .top))))
      (.iff' (pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs))))
        (.imp (pure_entry (.wk (.wk (.wk ht))) (.wk (.wk .top)) (.wk (.wk (.wk hs))))
          (pure_entry (.wk (.wk (.wk ht))) (.wk .top) (.wk (.wk (.wk hs))))))
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 4 .top (.wk (.wk .top)) (.wk .top))))
      (.iff' (pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs))))
        (pure_allValue (.wk (.wk (.wk hn))) (.wk (.wk (.wk hv)))
          (.wk (.wk (.wk ht))) (.wk (.wk (.wk hs))) (.wk (.wk .top)) (.wk .top)))

theorem pure_fullTable {n V F S : Γ → α}
    (hn : Var i n) (hv : Var i V) (hf : Var i F) (ht : Var i S) :
    Pure r i (fun z => FullTable r (n z) (V z) (F z) (S z)) := by
  unfold FullTable
  apply Pure.both
  · exact pure_tableDomain hn hv hf ht
  apply Pure.all
  exact .imp (pure_maps .top (.wk hn) (.wk hv))
    (pure_rulesAt (.wk hn) (.wk hv) (.wk hf) (.wk ht) .top)

#print axioms pure_maps
#print axioms pure_fullTable
end LTF.TOP2
