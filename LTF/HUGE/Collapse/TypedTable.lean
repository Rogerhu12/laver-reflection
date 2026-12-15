import LTF.HUGE.Collapse.TypedLanguage
import LTF.TOP2.Table

/-! Scoped version of TOP2.TablePure for use with object separation. -/
namespace LTF.HUGE.Standard.Collapse.Typed
open LTF.TOP2
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps FunctionOn)
open LTF.CHOICE (SlotVar TypedPure Scope)
variable {α β Γ : Type} [Scope α Γ] {r : α → α → Prop} {i : β → α}

theorem pure_functionOn {s n : Γ → α} (hs : SlotVar i s) (hn : SlotVar i n) :
    TypedPure r i (fun z => FunctionOn r (s z) (n z)) := by
  unfold FunctionOn
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp
    · exact .mem .top (.wk hs)
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.wk (.wk (.wk hn))))
      (pure_pair (.wk (.wk .top)) (.wk .top) .top)
  · apply TypedPure.all
    apply TypedPure.imp
    · exact .mem .top (.wk hn)
    apply TypedPure.ex
    apply TypedPure.both
    · exact pure_entry (.wk (.wk hs)) (.wk .top) .top
    apply TypedPure.all
    exact .imp (pure_entry (.wk (.wk (.wk hs))) (.wk (.wk .top)) .top)
      (.eq (.wk .top) .top)

theorem pure_maps {s n V : Γ → α} (hs : SlotVar i s) (hn : SlotVar i n) (hv : SlotVar i V) :
    TypedPure r i (fun z => Maps r (s z) (n z) (V z)) := by
  unfold Maps
  apply TypedPure.both
  · exact pure_functionOn hs hn
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (pure_entry (.wk (.wk hs)) (.wk .top) .top) (.mem .top (.wk (.wk hv)))

theorem pure_agreesOff {j s t : Γ → α} (hj : SlotVar i j) (hs : SlotVar i s) (ht : SlotVar i t) :
    TypedPure r i (fun z => AgreesOff r (j z) (s z) (t z)) := by
  unfold AgreesOff
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.both (.neg (.eq (.wk .top) (.wk (.wk hj))))
    (pure_entry (.wk (.wk hs)) (.wk .top) .top))
    (pure_entry (.wk (.wk ht)) (.wk .top) .top)

theorem pure_allValue {n V S s j a : Γ → α} (hn : SlotVar i n) (hv : SlotVar i V)
    (ht : SlotVar i S) (hs : SlotVar i s) (hj : SlotVar i j) (ha : SlotVar i a) :
    TypedPure r i (fun z => AllValue r (n z) (V z) (S z) (s z) (j z) (a z)) := by
  unfold AllValue
  apply TypedPure.all
  exact .imp (.both (pure_maps .top (.wk hn) (.wk hv))
    (pure_agreesOff (.wk hj) (.wk hs) .top)) (pure_entry (.wk ht) (.wk ha) .top)

theorem pure_tableDomain {n V F S : Γ → α}
    (hn : SlotVar i n) (hv : SlotVar i V) (hf : SlotVar i F) (ht : SlotVar i S) :
    TypedPure r i (fun z => TableDomain r (n z) (V z) (F z) (S z)) := by
  unfold TableDomain
  apply TypedPure.all
  apply TypedPure.imp
  · exact .mem .top (.wk ht)
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hf))))
    (.both (pure_maps .top (.wk (.wk (.wk hn))) (.wk (.wk (.wk hv))))
      (pure_pair (.wk (.wk .top)) (.wk .top) .top))

private theorem pure_atomRule (k : Nat) (P : α → α → Prop)
    (hp : ∀ {Δ : Type} [Scope α Δ] {x y : Δ → α}, SlotVar i x → SlotVar i y →
      TypedPure r i (fun z => P (x z) (y z)))
    {n S s : Γ → α} (hn : SlotVar i n) (ht : SlotVar i S) (hs : SlotVar i s) :
    TypedPure r i (fun z => H6.Atomic.Rule r k P (n z) (S z) (s z)) := by
  unfold H6.Atomic.Rule
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp
  · exact .both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hn))))
        (pure_node k .top (.wk (.wk .top)) (.wk .top)))
  apply TypedPure.iff'
  · exact pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs)))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (pure_entry (.wk (.wk (.wk (.wk (.wk hs)))))
      (.wk (.wk (.wk (.wk .top)))) (.wk .top))
    (.both (pure_entry (.wk (.wk (.wk (.wk (.wk hs))))) (.wk (.wk (.wk .top))) .top)
      (hp (.wk .top) .top))

theorem pure_rulesAt {n V F S s : Γ → α}
    (hn : SlotVar i n) (hv : SlotVar i V) (hf : SlotVar i F) (ht : SlotVar i S) (hs : SlotVar i s) :
    TypedPure r i (fun z => RulesAt r (n z) (V z) (F z) (S z) (s z)) := by
  unfold RulesAt
  apply TypedPure.both
  · exact pure_atomRule 0 Eq (fun x y => .eq x y) hn ht hs
  apply TypedPure.both
  · exact pure_atomRule 1 r (fun x y => .mem x y) hn ht hs
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk .top) (.wk (.wk hf))) (pure_tagged 2 .top (.wk .top)))
      (.iff' (pure_entry (.wk (.wk ht)) .top (.wk (.wk hs)))
        (.neg (pure_entry (.wk (.wk ht)) (.wk .top) (.wk (.wk hs)))))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hf))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 3 .top (.wk (.wk .top)) (.wk .top))))
      (.iff' (pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs))))
        (.imp (pure_entry (.wk (.wk (.wk ht))) (.wk (.wk .top)) (.wk (.wk (.wk hs))))
          (pure_entry (.wk (.wk (.wk ht))) (.wk .top) (.wk (.wk (.wk hs))))))
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.both (.mem (.wk (.wk .top)) (.wk (.wk (.wk hn))))
      (.both (.mem (.wk .top) (.wk (.wk (.wk hf))))
        (pure_node 4 .top (.wk (.wk .top)) (.wk .top))))
      (.iff' (pure_entry (.wk (.wk (.wk ht))) .top (.wk (.wk (.wk hs))))
        (pure_allValue (.wk (.wk (.wk hn))) (.wk (.wk (.wk hv)))
          (.wk (.wk (.wk ht))) (.wk (.wk (.wk hs))) (.wk (.wk .top)) (.wk .top)))

theorem pure_fullTable {n V F S : Γ → α}
    (hn : SlotVar i n) (hv : SlotVar i V) (hf : SlotVar i F) (ht : SlotVar i S) :
    TypedPure r i (fun z => FullTable r (n z) (V z) (F z) (S z)) := by
  unfold FullTable
  apply TypedPure.both
  · exact pure_tableDomain hn hv hf ht
  apply TypedPure.all
  exact .imp (pure_maps .top (.wk hn) (.wk hv))
    (pure_rulesAt (.wk hn) (.wk hv) (.wk hf) (.wk ht) .top)

#print axioms pure_fullTable
end LTF.HUGE.Standard.Collapse.Typed
