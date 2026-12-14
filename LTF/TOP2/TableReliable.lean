import LTF.TOP2.TableBuild

/-!
# Two separations for a satisfaction table

A reliable partial calculation has an outer clause at every point
of its domain and agrees there with every other partial calculation.
A code is ready if its immediate children have reliable calculations.
They need not be covered by the same one.

Separate the ready domain and evaluate one clause using the union of
the partial calculations at its children. Each reliable child is ready
itself. On every ready code the resulting row agrees with any partial
calculation covering that code. Hence the two separated objects already
constitute a reliable calculation, and the ready domain is closed.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {n V F B D E S T p s : α}

namespace Table

/-- Agreement concerns every assignment in the actual interpretation.
Only the calculation whose reliability is asserted needs a legal head
at each point. Its competitors are arbitrary partial calculations. -/
def Reliable (r : α → α → Prop) (n V F D S : α) :=
  Partial r n V F D S ∧ ∀ p, r p D →
    (∃ c : Clause α, c.Valid r n F p) ∧
    ∀ E T, Partial r n V F E T → Overlap r n V D S E T p

def Covered (r : α → α → Prop) (n V F p : α) :=
  ∃ D S, Reliable r n V F D S ∧ r p D

def Ready (r : α → α → Prop) (n V F p : α) :=
  ∃ c : Clause α, c.Valid r n F p ∧ ∀ a, c.Uses a → Covered r n V F a

/-- The quantifier still tests every updated assignment. No choice
of a child calculation is made before quantifying over assignments. -/
def Clause.fromChildren (c : Clause α) (r : α → α → Prop) (n V F s : α) : Prop :=
  match c with
  | .equal i j => ∃ x y, Entry r s i x ∧ Entry r s j y ∧ x = y
  | .member i j => ∃ x y, Entry r s i x ∧ Entry r s j y ∧ r x y
  | .neg a => ¬ Collected r n V F a s
  | .imp a b => Collected r n V F a s → Collected r n V F b s
  | .all i a => ∀ t, Maps r t n V ∧ AgreesOff r i s t → Collected r n V F a t

def Step (r : α → α → Prop) (n V F p s : α) :=
  r p F ∧ Maps r s n V ∧ Clause.Each fun c => c.Valid r n F p → c.fromChildren r n V F s

theorem Covered.ready (h : Covered r n V F p) : Ready r n V F p := by
  obtain ⟨D,T,g,hp⟩ := h
  obtain ⟨c,v⟩ := (g.2 p hp).1
  exact ⟨c,v,fun a u => ⟨D,T,g,(g.1.atCode hp v).1 a u⟩⟩

theorem Ready.child (h : Ready r n V F p) {c : Clause α} (v : c.Valid r n F p)
    {a : α} (u : c.Uses a) : Covered r n V F a := by
  obtain ⟨d,w,known⟩ := h
  have eq := v.unique w
  subst d
  exact known a u

/-- A single reliable calculation compares any two partial results.
This uses no separation on the intersection of their domains. -/
theorem Covered.entry (h : Covered r n V F p) (g : Partial r n V F E T)
    (hp : r p F) (he : r p E) (s : α) (hs : Maps r s n V) :
    Collected r n V F p s ↔ Entry r T p s := by
  obtain ⟨D,S,good,hd⟩ := h
  have agree := (good.2 p hd).2
  constructor
  · rintro ⟨_,_,A,U,f,ha,e⟩
    exact (agree E T g hd he s hs).mp ((agree A U f hd ha s hs).mpr e)
  · exact fun e => ⟨hp,hs,E,T,g,he,e⟩

theorem Clause.fromChildren_iff (c : Clause α) (hs : Maps r s n V)
    (child : ∀ a, c.Uses a → ∀ t, Maps r t n V →
      (Collected r n V F a t ↔ Entry r T a t)) :
    c.fromChildren r n V F s ↔ c.Value r n V T s := by
  cases c with
  | equal _ _ => exact Iff.rfl
  | member _ _ => exact Iff.rfl
  | neg a => exact not_congr (child a rfl s hs)
  | imp a b => exact imp_congr (child a (Or.inl rfl) s hs) (child b (Or.inr rfl) s hs)
  | all i a =>
    constructor
    · exact fun f t ht => (child a rfl t ht.1).mp (f t ht)
    · exact fun f t ht => (child a rfl t ht.1).mpr (f t ht)

theorem stepAt (hp : r p F) {c : Clause α} (v : c.Valid r n F p) (s : α) :
    Step r n V F p s ↔ Maps r s n V ∧ c.fromChildren r n V F s := by
  constructor
  · exact fun h => ⟨h.2.1,Clause.each_iff.mp h.2.2 c v⟩
  · rintro ⟨hs,h⟩
    refine ⟨hp,hs,Clause.each_iff.mpr ?_⟩
    intro d w
    rw [w.unique v]
    exact h

variable (readStep : ∀ p s, Entry r S p s ↔ Step r n V F p s)
include readStep

theorem step_iff (hp : r p F) {c : Clause α} (v : c.Valid r n F p)
    (hs : Maps r s n V) : Entry r S p s ↔ c.fromChildren r n V F s :=
  (readStep p s).trans ((stepAt hp v s).trans (and_iff_right hs))

theorem Ready.agree (h : Ready r n V F p) (hp : r p F)
    (g : Partial r n V F E T) (he : r p E) : Same r n V S T p := by
  obtain ⟨c,v,known⟩ := h
  obtain ⟨down,rule⟩ := g.atCode he v
  intro s hs
  have value := c.fromChildren_iff hs
    (fun a u => (known a u).entry g (v.child u) (down a u))
  exact (step_iff readStep hp v hs).trans (value.trans (rule s hs).symm)

theorem Covered.read (h : Covered r n V F p) (hp : r p F)
    (s : α) (hs : Maps r s n V) : Collected r n V F p s ↔ Entry r S p s := by
  obtain ⟨E,T,g,he⟩ := h
  have cover : Covered r n V F p := ⟨E,T,g,he⟩
  exact (cover.entry g.1 hp he s hs).trans (Ready.agree readStep cover.ready hp g.1 he s hs).symm

/-- A single table suffices simultaneously for all the ready codes.
In particular it includes inputs whose two children were certified
using completely different partial domains. -/
theorem reliableStepOn (cover : ∀ p, r p D → r p F ∧ Ready r n V F p)
    (down : ∀ p, r p D → ∀ c : Clause α, c.Valid r n F p → ∀ a, c.Uses a → r a D) :
    Reliable r n V F D S := by
  constructor
  · intro p hd
    obtain ⟨hp,ready⟩ := cover p hd
    apply Clause.each_iff.mpr
    intro c v
    have known (a : α) (u : c.Uses a) := ready.child v u
    refine ⟨down p hd c v,?_⟩
    intro s hs
    exact (step_iff readStep hp v hs).trans
      (c.fromChildren_iff hs (fun a u => Covered.read readStep (known a u) (v.child u)))
  · intro p hd
    obtain ⟨hp,ready⟩ := cover p hd
    refine ⟨?_,fun _ _ g _ he => Ready.agree readStep ready hp g he⟩
    obtain ⟨c,v,_⟩ := ready
    exact ⟨c,v⟩

theorem reliableStep (row : ∀ p, r p D ↔ r p F ∧ Ready r n V F p) :
    Reliable r n V F D S := by
  apply reliableStepOn readStep (fun p => (row p).mp)
  intro p hd c v a u
  exact (row a).mpr ⟨v.child u,(((row p).mp hd).2.child v u).ready⟩

omit readStep in
theorem generatedFrom (sub : ∀ a, r a D → r a F)
    (step : ∀ p, ∀ c : Clause α, c.Valid r n F p → (∀ a, c.Uses a → r a D) → r p D) :
    Generated r n D := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j p ⟨hi,hj,he|hm⟩
    · exact step p (.equal i j) ⟨hi,hj,he⟩ (fun _ u => False.elim u)
    · exact step p (.member i j) ⟨hi,hj,hm⟩ (fun _ u => False.elim u)
  · rintro a p ⟨ha,code⟩
    apply step p (.neg a) ⟨sub a ha,code⟩
    intro x u
    exact (show x = a from u).symm ▸ ha
  · rintro a b p ⟨ha,hb,code⟩
    apply step p (.imp a b) ⟨sub a ha,sub b hb,code⟩
    intro x u
    rcases (show x = a ∨ x = b from u) with rfl|rfl
    · exact ha
    · exact hb
  · rintro i a p ⟨hi,ha,code⟩
    apply step p (.all i a) ⟨hi,sub a ha,code⟩
    intro x u
    exact (show x = a from u).symm ▸ ha

omit readStep in
theorem Reliable.generated (h : Reliable r n V F D S) (gen : Generated r n F)
    (row : ∀ p, r p D ↔ r p F ∧ Ready r n V F p) : Generated r n D := by
  have sub (a : α) (ha : r a D) := ((row a).mp ha).1
  have step (p : α) (c : Clause α) (v : c.Valid r n F p)
      (down : ∀ a, c.Uses a → r a D) : r p D :=
    (row p).mpr ⟨v.parent gen,c,v,fun a u => ⟨D,S,h,down a u⟩⟩
  exact generatedFrom sub step

end Table

/-- Two object-language cuts from one pair bound. No additional
pairing, adjunction or comprehension principle enters this proof. -/
theorem fullTableOfStep (lang : Language r n F) (box : Table.Box r n V F B)
    (domain : G.Row r (fun p => r p F ∧ Table.Ready r n V F p))
    (entries : G.Slice r (G.Scan r (Table.Step r n V F))) :
    ∃ S, FullTable r n V F S := by
  obtain ⟨D,row⟩ := domain
  obtain ⟨S,typed,readStep⟩ := box.select (R := Table.Step r n V F)
    (fun _ _ h => ⟨h.1,h.2.1⟩) entries
  have cert := Table.reliableStep readStep row
  exact ⟨S,cert.1.complete lang.1 typed (lang.2 D (cert.generated lang.1 row))⟩

#print axioms Table.stepAt
#print axioms Table.Ready.agree
#print axioms Table.reliableStep
#print axioms Table.Reliable.generated
#print axioms fullTableOfStep
end LTF.TOP2
