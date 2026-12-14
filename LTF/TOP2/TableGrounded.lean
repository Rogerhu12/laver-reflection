import LTF.TOP2.TableReliable

/-!
# Building the language and the table with the same two tests

A grounded calculation is reliable and its domain lies inside every
constructor-closed object. To put a code into the new domain, require
a legal outer clause and a grounded calculation at each child.
Reinterpreting that clause over an arbitrary closed object then puts
the code itself in that object.

The first calculation can start from a bound larger than the intended
language. It gives a least language. Repeating the same two tests
with this language as bound excludes all extraneous entries.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry)
variable {α : Type} {r : α → α → Prop} {n V F B D S T p : α}

namespace Table

def Grounded (r : α → α → Prop) (n V F D S : α) :=
  Reliable r n V F D S ∧ ∀ G, Generated r n G → ∀ p, r p D → r p G

def GroundReady (r : α → α → Prop) (n V F p : α) :=
  ∃ c : Clause α, c.Valid r n F p ∧ ∀ a, c.Uses a →
    ∃ D S, Grounded r n V F D S ∧ r a D

theorem Grounded.ready (h : Grounded r n V F D S) (hp : r p D) :
    GroundReady r n V F p := by
  obtain ⟨c,v⟩ := (h.1.2 p hp).1
  exact ⟨c,v,fun a u => ⟨D,S,h,(h.1.1.atCode hp v).1 a u⟩⟩

theorem GroundReady.ready (h : GroundReady r n V F p) : Ready r n V F p := by
  obtain ⟨c,v,cert⟩ := h
  refine ⟨c,v,?_⟩
  intro a u
  obtain ⟨D,S,g,ha⟩ := cert a u
  exact ⟨D,S,g.1,ha⟩

theorem GroundReady.down (h : GroundReady r n V F p) {c : Clause α}
    (v : c.Valid r n F p) {a : α} (u : c.Uses a) : GroundReady r n V F a := by
  obtain ⟨d,w,cert⟩ := h
  have eq := v.unique w
  subst d
  obtain ⟨D,S,g,ha⟩ := cert a u
  exact g.ready ha

/-- Membership of the immediate children is the only part of
validity depending on the chosen language object. -/
theorem Clause.Valid.rebase {G : α} {c : Clause α} (v : c.Valid r n F p)
    (put : ∀ a, c.Uses a → r a G) : c.Valid r n G p := by
  cases c with
  | equal _ _ => exact v
  | member _ _ => exact v
  | neg a => exact ⟨put a rfl,v.2⟩
  | imp a b => exact ⟨put a (Or.inl rfl),put b (Or.inr rfl),v.2.2⟩
  | all _ a => exact ⟨v.1,put a rfl,v.2.2⟩

theorem GroundReady.inClosed (h : GroundReady r n V F p)
    (G : α) (g : Generated r n G) : r p G := by
  obtain ⟨c,v,cert⟩ := h
  have put (a : α) (u : c.Uses a) : r a G := by
    obtain ⟨D,S,good,ha⟩ := cert a u
    exact good.2 G g a ha
  exact (v.rebase put).parent g

theorem groundedStep (read : ∀ p s, Entry r S p s ↔ Step r n V F p s)
    (row : ∀ p, r p D ↔ r p F ∧ GroundReady r n V F p) :
    Grounded r n V F D S := by
  constructor
  · apply reliableStepOn read
    · intro p hp
      obtain ⟨part,ready⟩ := (row p).mp hp
      exact ⟨part,ready.ready⟩
    · intro p hp c v a u
      exact (row a).mpr ⟨v.child u,((row p).mp hp).2.down v u⟩
  · exact fun G g p hp => ((row p).mp hp).2.inClosed G g

theorem Grounded.language (h : Grounded r n V F D S) (gen : Generated r n F)
    (row : ∀ p, r p D ↔ r p F ∧ GroundReady r n V F p) : Language r n D := by
  have sub (a : α) (ha : r a D) := ((row a).mp ha).1
  refine ⟨generatedFrom sub ?_,h.2⟩
  intro p c v down
  exact (row p).mpr ⟨v.parent gen,c,v,fun a u => ⟨D,S,h,down a u⟩⟩

end Table

/-- The provisional row need only be correct on the new language.
The absence of stray entries refers to the original bound F. -/
theorem groundedCalculation (gen : Generated r n F) (box : Table.Box r n V F B)
    (domain : G.Row r (fun p => r p F ∧ Table.GroundReady r n V F p))
    (entries : G.Slice r (G.Scan r (Table.Step r n V F))) :
    ∃ D S, Language r n D ∧ Table.Grounded r n V F D S ∧ TableDomain r n V F S := by
  obtain ⟨D,row⟩ := domain
  obtain ⟨S,typed,read⟩ := box.select (R := Table.Step r n V F)
    (fun _ _ h => ⟨h.1,h.2.1⟩) entries
  have cert := Table.groundedStep read row
  exact ⟨D,S,cert.language gen row,cert,typed⟩

/-- If the original bound is the language, every one of its codes
belongs to the grounded domain and the provisional row is full. -/
theorem fullTableOfGrounded (lang : Language r n F) (box : Table.Box r n V F B)
    (domain : G.Row r (fun p => r p F ∧ Table.GroundReady r n V F p))
    (entries : G.Slice r (G.Scan r (Table.Step r n V F))) :
    ∃ S, FullTable r n V F S := by
  obtain ⟨D,S,h,g,typed⟩ := groundedCalculation lang.1 box domain entries
  exact ⟨S,g.1.1.complete lang.1 typed (lang.2 D h.1)⟩

#print axioms Table.GroundReady.inClosed
#print axioms Table.groundedStep
#print axioms Table.Grounded.language
#print axioms groundedCalculation
#print axioms fullTableOfGrounded
end LTF.TOP2
