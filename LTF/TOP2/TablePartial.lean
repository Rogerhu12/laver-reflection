import LTF.TOP2.Table
import LTF.TOP2.LanguageRows

/-!
# Compatibility of internal partial satisfaction relations

A partial calculation consists of two objects, a domain D of formula
codes and a relation S. A code in D must have all its immediate subformulas
in D, and its row must satisfy its defining equation on every assignment.
Entries outside this part of the calculation are immaterial. Agreement
on the intersection follows from the *internal* least-language condition.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Tagged Node)
variable {α : Type} {r : α → α → Prop} {n V F D E S T p s : α}

namespace Table

/-- The five outer shapes of an equation. These are one-step views,
without an external inductive type for formulas. -/
inductive Clause (α : Type) where
  | equal (i j : α)
  | member (i j : α)
  | neg (a : α)
  | imp (a b : α)
  | all (i a : α)

namespace Clause

def Valid (c : Clause α) (r : α → α → Prop) (n F p : α) : Prop :=
  match c with
  | .equal i j => r i n ∧ r j n ∧ Node r 0 p i j
  | .member i j => r i n ∧ r j n ∧ Node r 1 p i j
  | .neg a => r a F ∧ Tagged r 2 p a
  | .imp a b => r a F ∧ r b F ∧ Node r 3 p a b
  | .all i a => r i n ∧ r a F ∧ Node r 4 p i a

def Uses (c : Clause α) (x : α) : Prop :=
  match c with
  | .equal _ _ | .member _ _ => False
  | .neg a | .all _ a => x = a
  | .imp a b => x = a ∨ x = b

def Value (c : Clause α) (r : α → α → Prop) (n V S s : α) : Prop :=
  match c with
  | .equal i j => ∃ x y, Entry r s i x ∧ Entry r s j y ∧ x = y
  | .member i j => ∃ x y, Entry r s i x ∧ Entry r s j y ∧ r x y
  | .neg a => ¬ Entry r S a s
  | .imp a b => Entry r S a s → Entry r S b s
  | .all i a => AllValue r n V S s i a

/-- Expand a test into a fixed conjunction with only object quantifiers.
This is the form used in the separation predicates. -/
def Each (P : Clause α → Prop) :=
  (∀ i j, P (.equal i j)) ∧ (∀ i j, P (.member i j)) ∧
  (∀ a, P (.neg a)) ∧ (∀ a b, P (.imp a b)) ∧ (∀ i a, P (.all i a))

theorem each_iff {P : Clause α → Prop} : Each P ↔ ∀ c, P c := by
  constructor
  · rintro ⟨he,hm,hn,hi,ha⟩ c
    cases c with
    | equal i j => exact he i j
    | member i j => exact hm i j
    | neg a => exact hn a
    | imp a b => exact hi a b
    | all i a => exact ha i a
  · intro h
    exact ⟨fun _ _ => h _,fun _ _ => h _,fun _ => h _,fun _ _ => h _,fun _ _ => h _⟩

def tag : Clause α → Nat
  | .equal _ _ => 0
  | .member _ _ => 1
  | .neg _ => 2
  | .imp _ _ => 3
  | .all _ _ => 4

variable {c d : Clause α}

private theorem nodeTag {k : Nat} {i j : α} (h : Node r k p i j) :
    ∃ x, Tagged r k p x := by
  obtain ⟨x,_,t⟩ := h
  exact ⟨x,t⟩

theorem Valid.tagged (h : c.Valid r n F p) : ∃ x, Tagged r c.tag p x := by
  cases c with
  | equal _ _ => exact nodeTag h.2.2
  | member _ _ => exact nodeTag h.2.2
  | neg a => exact ⟨a,h.2⟩
  | imp _ _ => exact nodeTag h.2.2
  | all _ _ => exact nodeTag h.2.2

theorem Valid.unique (h : c.Valid r n F p) (g : d.Valid r n F p) : c = d := by
  obtain ⟨_,ht⟩ := h.tagged
  obtain ⟨_,gt⟩ := g.tagged
  have e := (tagged_inj ht gt).1
  cases c <;> cases d <;> simp [tag] at e
  · obtain ⟨_,rfl,rfl⟩ := node_inj h.2.2 g.2.2
    rfl
  · obtain ⟨_,rfl,rfl⟩ := node_inj h.2.2 g.2.2
    rfl
  · obtain ⟨_,rfl⟩ := tagged_inj h.2 g.2
    rfl
  · obtain ⟨_,rfl,rfl⟩ := node_inj h.2.2 g.2.2
    rfl
  · obtain ⟨_,rfl,rfl⟩ := node_inj h.2.2 g.2.2
    rfl

theorem Valid.child (h : c.Valid r n F p) {a : α} (u : c.Uses a) : r a F := by
  cases c with
  | equal _ _ => exact False.elim u
  | member _ _ => exact False.elim u
  | neg x => exact (show a = x from u).symm ▸ h.1
  | imp x y =>
    rcases (show a = x ∨ a = y from u) with rfl|rfl
    · exact h.1
    · exact h.2.1
  | all _ x => exact (show a = x from u).symm ▸ h.2.1

theorem Valid.parent (h : c.Valid r n F p) (gen : Generated r n F) : r p F := by
  cases c with
  | equal i j => exact gen.1 i j p ⟨h.1,h.2.1,.inl h.2.2⟩
  | member i j => exact gen.1 i j p ⟨h.1,h.2.1,.inr h.2.2⟩
  | neg a => exact gen.2.1 a p h
  | imp a b => exact gen.2.2.1 a b p h
  | all i a => exact gen.2.2.2 i a p h

end Clause

def Same (r : α → α → Prop) (n V S T p : α) :=
  ∀ s, Maps r s n V → (Entry r S p s ↔ Entry r T p s)

/-- In the universal case the hypothesis is applied at every allowed
updated assignment, even when the current variable has already been bound. -/
theorem Clause.value_congr (c : Clause α) (hs : Maps r s n V)
    (same : ∀ a, c.Uses a → Same r n V S T a) :
    c.Value r n V S s ↔ c.Value r n V T s := by
  cases c with
  | equal _ _ => exact Iff.rfl
  | member _ _ => exact Iff.rfl
  | neg a => exact not_congr (same a rfl s hs)
  | imp a b =>
    have left := same a (Or.inl rfl) s hs
    have right := same b (Or.inr rfl) s hs
    exact ⟨fun f h => right.mp (f (left.mpr h)),fun f h => right.mpr (f (left.mp h))⟩
  | all i a =>
    constructor
    · intro f t ht
      exact (same a rfl t ht.1).mp (f t ht)
    · intro f t ht
      exact (same a rfl t ht.1).mpr (f t ht)

/-- Closure downwards and consistency at each code of D. The only
quantified variables in the expanded predicate range over objects. -/
def Partial (r : α → α → Prop) (n V F D S : α) :=
  ∀ p, r p D → Clause.Each fun c => c.Valid r n F p →
    (∀ a, c.Uses a → r a D) ∧
    ∀ s, Maps r s n V → (Entry r S p s ↔ c.Value r n V S s)

theorem Partial.atCode (h : Partial r n V F D S) (hp : r p D) {c : Clause α}
    (v : c.Valid r n F p) :
    (∀ a, c.Uses a → r a D) ∧
    ∀ s, Maps r s n V → (Entry r S p s ↔ c.Value r n V S s) :=
  Clause.each_iff.mp (h p hp) c v

def Overlap (r : α → α → Prop) (n V D S E T p : α) :=
  r p D → r p E → Same r n V S T p

theorem Partial.compatible (lang : Language r n F)
    (h : Partial r n V F D S) (g : Partial r n V F E T)
    (cut : G.Row r (fun p => r p F ∧ Overlap r n V D S E T p)) :
    ∀ p, r p F → Overlap r n V D S E T p := by
  have step (p : α) (c : Clause α) (v : c.Valid r n F p)
      (ih : ∀ a, c.Uses a → Overlap r n V D S E T a) :
      Overlap r n V D S E T p := by
    intro hd he s hs
    obtain ⟨down,d⟩ := h.atCode hd v
    obtain ⟨down',e⟩ := g.atCode he v
    have same (a : α) (u : c.Uses a) := ih a u (down a u) (down' a u)
    exact (d s hs).trans ((c.value_congr hs same).trans (e s hs).symm)
  apply lang.induct (P := Overlap r n V D S E T) cut
  · intro i j p hi hj code
    rcases code with he|hm
    · exact step p (.equal i j) ⟨hi,hj,he⟩ (fun _ u => False.elim u)
    · exact step p (.member i j) ⟨hi,hj,hm⟩ (fun _ u => False.elim u)
  · intro a p ha ih code
    apply step p (.neg a) ⟨ha,code⟩
    intro x u
    exact (show x = a from u).symm ▸ ih
  · intro a b p ha hb ia ib code
    apply step p (.imp a b) ⟨ha,hb,code⟩
    intro x u
    rcases (show x = a ∨ x = b from u) with rfl|rfl
    · exact ia
    · exact ib
  · intro i a p hi ha ih code
    apply step p (.all i a) ⟨hi,ha,code⟩
    intro x u
    exact (show x = a from u).symm ▸ ih

theorem Partial.complete (h : Partial r n V F D S) (gen : Generated r n F)
    (dom : TableDomain r n V F S) (cover : ∀ p, r p F → r p D) :
    FullTable r n V F S := by
  have equation (p : α) (c : Clause α) (v : c.Valid r n F p) :=
    (h.atCode (cover p (v.parent gen)) v).2
  refine ⟨dom,?_⟩
  intro s hs
  exact ⟨fun i j p v => equation p (.equal i j) v s hs,
    fun i j p v => equation p (.member i j) v s hs,
    fun a p v => equation p (.neg a) v s hs,
    fun a b p v => equation p (.imp a b) v s hs,
    fun i a p v => equation p (.all i a) v s hs⟩

end Table

theorem FullTable.partialCalc (h : FullTable r n V F S) :
    Table.Partial r n V F F S := by
  intro p _
  apply Table.Clause.each_iff.mpr
  intro c v
  refine ⟨fun _ u => v.child u,?_⟩
  intro s hs
  have e := h.2 s hs
  cases c with
  | equal i j => exact e.1 i j p v
  | member i j => exact e.2.1 i j p v
  | neg a => exact e.2.2.1 a p v
  | imp a b => exact e.2.2.2.1 a b p v
  | all i a => exact e.2.2.2.2 i a p v

/-- Internal uniqueness on every assignment. Agreement of any two
candidate answers needs a single separation in the common language. -/
theorem FullTable.same (lang : Language r n F) (h : FullTable r n V F S)
    (g : FullTable r n V F T)
    (cut : G.Row r (fun p => r p F ∧ Table.Overlap r n V F S F T p))
    (p : α) (hp : r p F) : Table.Same r n V S T p :=
  Table.Partial.compatible lang h.partialCalc g.partialCalc cut p hp hp hp

#print axioms Table.Partial.compatible
#print axioms FullTable.same
end LTF.TOP2
