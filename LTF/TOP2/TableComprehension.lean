import LTF.TOP2.TableBuild
import LTF.TOP2.TablePure

/-!
# The separation instances for the satisfaction construction

Every predicate used by the partial-table argument is a pure first-order
predicate. The case analysis on the five possible heads is a fixed finite
conjunction. In particular, comprehension here quantifies over objects of
the interpretation, without using a predicate for external satisfaction.
-/
namespace LTF.TOP2
open LTF.G (Pure Var)
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
variable {α β Γ : Type} {r : α → α → Prop} {i : β → α}

namespace Table

/-- An outer shape whose one or two arguments are variables or allowed
parameters of the context. -/
inductive Coded (i : β → α) : {Γ : Type} → (Γ → Clause α) → Prop where
  | equal {Γ : Type} {a b : Γ → α} : Var i a → Var i b →
      Coded i (fun z => .equal (a z) (b z))
  | member {Γ : Type} {a b : Γ → α} : Var i a → Var i b →
      Coded i (fun z => .member (a z) (b z))
  | neg {Γ : Type} {a : Γ → α} : Var i a → Coded i (fun z => .neg (a z))
  | imp {Γ : Type} {a b : Γ → α} : Var i a → Var i b →
      Coded i (fun z => .imp (a z) (b z))
  | all {Γ : Type} {a b : Γ → α} : Var i a → Var i b →
      Coded i (fun z => .all (a z) (b z))

namespace Coded
variable {c : Γ → Clause α}

theorem wk (h : Coded i c) : Coded i (fun z : α × Γ => c z.2) := by
  cases h with
  | equal x y => exact .equal (.wk x) (.wk y)
  | member x y => exact .member (.wk x) (.wk y)
  | neg x => exact .neg (.wk x)
  | imp x y => exact .imp (.wk x) (.wk y)
  | all x y => exact .all (.wk x) (.wk y)

theorem valid (h : Coded i c) {n F p : Γ → α}
    (hn : Var i n) (hf : Var i F) (hp : Var i p) :
    Pure r i (fun z => (c z).Valid r (n z) (F z) (p z)) := by
  cases h with
  | equal x y => exact .both (.mem x hn) (.both (.mem y hn) (pure_node 0 hp x y))
  | member x y => exact .both (.mem x hn) (.both (.mem y hn) (pure_node 1 hp x y))
  | neg x => exact .both (.mem x hf) (pure_tagged 2 hp x)
  | imp x y => exact .both (.mem x hf) (.both (.mem y hf) (pure_node 3 hp x y))
  | all x y => exact .both (.mem x hn) (.both (.mem y hf) (pure_node 4 hp x y))

theorem uses (h : Coded i c) {a : Γ → α} (ha : Var i a) :
    Pure r i (fun z => (c z).Uses (a z)) := by
  have empty : Pure r i (fun _ : Γ => False) := by
    have e : Pure r i (fun z => ¬ a z = a z) := .neg (.eq ha ha)
    simpa using e
  cases h with
  | equal _ _ => exact empty
  | member _ _ => exact empty
  | neg x => exact .eq ha x
  | imp x y => exact .either (.eq ha x) (.eq ha y)
  | all _ y => exact .eq ha y

theorem value (h : Coded i c) {n V S s : Γ → α}
    (hn : Var i n) (hv : Var i V) (ht : Var i S) (hs : Var i s) :
    Pure r i (fun z => (c z).Value r (n z) (V z) (S z) (s z)) := by
  cases h with
  | equal x y =>
    simp only [Clause.Value]
    apply Pure.ex
    apply Pure.ex
    exact .both (pure_entry (.wk (.wk hs)) (.wk (.wk x)) (.wk .top))
      (.both (pure_entry (.wk (.wk hs)) (.wk (.wk y)) .top) (.eq (.wk .top) .top))
  | member x y =>
    simp only [Clause.Value]
    apply Pure.ex
    apply Pure.ex
    exact .both (pure_entry (.wk (.wk hs)) (.wk (.wk x)) (.wk .top))
      (.both (pure_entry (.wk (.wk hs)) (.wk (.wk y)) .top) (.mem (.wk .top) .top))
  | neg x => exact .neg (pure_entry ht x hs)
  | imp x y => exact .imp (pure_entry ht x hs) (pure_entry ht y hs)
  | all x y => exact pure_allValue hn hv ht hs x y

theorem localRule (h : Coded i c) {n V F D S p : Γ → α}
    (hn : Var i n) (hv : Var i V) (hf : Var i F) (hd : Var i D)
    (ht : Var i S) (hp : Var i p) :
    Pure r i (fun z => (c z).Valid r (n z) (F z) (p z) →
      (∀ a, (c z).Uses a → r a (D z)) ∧ ∀ s, Maps r s (n z) (V z) →
        (Entry r (S z) (p z) s ↔ (c z).Value r (n z) (V z) (S z) s)) := by
  apply Pure.imp
  · exact h.valid hn hf hp
  apply Pure.both
  · apply Pure.all
    exact .imp (h.wk.uses .top) (.mem .top (.wk hd))
  · apply Pure.all
    exact .imp (pure_maps .top (.wk hn) (.wk hv))
      (.iff' (pure_entry (.wk ht) (.wk hp) .top) (h.wk.value (.wk hn) (.wk hv) (.wk ht) .top))

end Coded

/-- A single proof for each binder count handles the five conjunctions. -/
private theorem pure_each {P : Γ → Clause α → Prop}
    (one : ∀ c : α × Γ → Clause α, Coded i c → Pure r i (fun z : α × Γ => P z.2 (c z)))
    (two : ∀ c : α × α × Γ → Clause α, Coded i c → Pure r i (fun z : α × α × Γ => P z.2.2 (c z))) :
    Pure r i (fun z => Clause.Each (P z)) := by
  unfold Clause.Each
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    exact two _ (.equal (.wk .top) .top)
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    exact two _ (.member (.wk .top) .top)
  apply Pure.both
  · apply Pure.all
    exact one _ (.neg .top)
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    exact two _ (.imp (.wk .top) .top)
  · apply Pure.all
    apply Pure.all
    exact two _ (.all (.wk .top) .top)

theorem pure_partial {n V F D S : Γ → α}
    (hn : Var i n) (hv : Var i V) (hf : Var i F) (hd : Var i D) (ht : Var i S) :
    Pure r i (fun z => Partial r (n z) (V z) (F z) (D z) (S z)) := by
  unfold Partial
  apply Pure.all
  apply Pure.imp
  · exact .mem .top (.wk hd)
  apply pure_each
  · intro c h
    exact h.localRule (.wk (.wk hn)) (.wk (.wk hv)) (.wk (.wk hf))
      (.wk (.wk hd)) (.wk (.wk ht)) (.wk .top)
  · intro c h
    exact h.localRule (.wk (.wk (.wk hn))) (.wk (.wk (.wk hv))) (.wk (.wk (.wk hf)))
      (.wk (.wk (.wk hd))) (.wk (.wk (.wk ht))) (.wk (.wk .top))

theorem pure_overlap {n V D S E T p : Γ → α} (hn : Var i n) (hv : Var i V)
    (hd : Var i D) (hs : Var i S) (he : Var i E) (ht : Var i T) (hp : Var i p) :
    Pure r i (fun z => Overlap r (n z) (V z) (D z) (S z) (E z) (T z) (p z)) := by
  unfold Overlap Same
  apply Pure.imp
  · exact .mem hp hd
  apply Pure.imp
  · exact .mem hp he
  apply Pure.all
  exact .imp (pure_maps .top (.wk hn) (.wk hv))
    (.iff' (pure_entry (.wk hs) (.wk hp) .top) (pure_entry (.wk ht) (.wk hp) .top))

theorem pure_done {n V F p : Γ → α} (hn : Var i n) (hv : Var i V)
    (hf : Var i F) (hp : Var i p) :
    Pure r i (fun z => Done r (n z) (V z) (F z) (p z)) := by
  unfold Done
  apply Pure.ex
  apply Pure.ex
  exact .both (pure_partial (.wk (.wk hn)) (.wk (.wk hv)) (.wk (.wk hf)) (.wk .top) .top)
    (.mem (.wk (.wk hp)) (.wk .top))

theorem pure_collected {n V F p s : Γ → α} (hn : Var i n) (hv : Var i V)
    (hf : Var i F) (hp : Var i p) (hs : Var i s) :
    Pure r i (fun z => Collected r (n z) (V z) (F z) (p z) (s z)) := by
  unfold Collected
  apply Pure.both
  · exact .mem hp hf
  apply Pure.both
  · exact pure_maps hs hn hv
  apply Pure.ex
  apply Pure.ex
  exact .both (pure_partial (.wk (.wk hn)) (.wk (.wk hv)) (.wk (.wk hf)) (.wk .top) .top)
    (.both (.mem (.wk (.wk hp)) (.wk .top)) (pure_entry .top (.wk (.wk hp)) (.wk (.wk hs))))

theorem pure_extension {n V F S p q s : Γ → α} (hn : Var i n) (hv : Var i V)
    (hf : Var i F) (ht : Var i S) (hp : Var i p) (hq : Var i q) (hs : Var i s) :
    Pure r i (fun z => Extension r (n z) (V z) (F z) (S z) (p z) (q z) (s z)) := by
  unfold Extension
  apply Pure.both
  · exact .mem hq hf
  apply Pure.both
  · exact pure_maps hs hn hv
  apply Pure.either
  · exact pure_entry ht hq hs
  apply Pure.both
  · exact .eq hq hp
  apply pure_each
  · intro c h
    exact .imp (h.valid (.wk hn) (.wk hf) (.wk hp))
      (h.value (.wk hn) (.wk hv) (.wk ht) (.wk hs))
  · intro c h
    exact .imp (h.valid (.wk (.wk hn)) (.wk (.wk hf)) (.wk (.wk hp)))
      (h.value (.wk (.wk hn)) (.wk (.wk hv)) (.wk (.wk ht)) (.wk (.wk hs)))

end Table

theorem tableCutsOfComprehension (comp : G.Comprehension r) (n V F : α) :
    TableCuts r n V F := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro D S E T
    exact comp (Table.Overlap r n V D S E T)
      (Table.pure_overlap (.param n) (.param V) (.param D) (.param S) (.param E)
        (.param T) .root) F
  · exact comp (Table.Done r n V F)
      (Table.pure_done (.param n) (.param V) (.param F) .root) F
  · apply comp
    unfold G.Scan
    apply Pure.ex
    apply Pure.ex
    exact .both (Table.pure_collected (.param n) (.param V) (.param F) (.wk .top) .top)
      (Pure.op (.wk .top) .top (.wk (.wk .root)))
  · intro D p
    exact comp (fun q => r q D ∨ q = p)
      (.either (.mem .root (.param D)) (.eq .root (.param p))) F
  · intro S p
    apply comp
    unfold G.Scan
    apply Pure.ex
    apply Pure.ex
    exact .both (Table.pure_extension (.param n) (.param V) (.param F)
      (.param S) (.param p) (.wk .top) .top) (Pure.op (.wk .top) .top (.wk (.wk .root)))

variable {n V F B S T : α}

theorem fullTableOfComprehension (lang : Language r n F) (box : Table.Box r n V F B)
    (comp : G.Comprehension r) : ∃ S, FullTable r n V F S :=
  fullTableOfBox lang box (tableCutsOfComprehension comp n V F)

/-- This comparison includes malformed inputs: neither table can contain
an entry outside the prescribed product. -/
theorem FullTable.entriesOfCuts (lang : Language r n F) (cuts : TableCuts r n V F)
    (h : FullTable r n V F S) (g : FullTable r n V F T) (p s : α) :
    Entry r S p s ↔ Entry r T p s := by
  by_cases valid : r p F ∧ Maps r s n V
  · exact FullTable.same lang h g (cuts.overlap F S F T)
      p valid.1 s valid.2
  · exact ⟨fun e => (valid (h.typed e)).elim,fun e => (valid (g.typed e)).elim⟩

theorem FullTable.entries_iff (lang : Language r n F) (comp : G.Comprehension r)
    (h : FullTable r n V F S) (g : FullTable r n V F T) (p s : α) :
    Entry r S p s ↔ Entry r T p s :=
  FullTable.entriesOfCuts lang (tableCutsOfComprehension comp n V F) h g p s

#print axioms tableCutsOfComprehension
#print axioms fullTableOfComprehension
#print axioms FullTable.entries_iff
end LTF.TOP2
