import LTF.TOP2.TablePartial

/-!
# An internal satisfaction relation from one pair bound and separation

Form the union of the compatible partial calculations by separation
inside a bound for formula/assignment pairs. A further pair of separations
extends that calculation by any formula whose immediate subformulas
already have rows. Its domain is therefore closed and contains the least
language. The construction never recurses on external formula codes.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {n V F B D S T p : α}

namespace Table

/-- One pair from each admissible fibre suffices, even if the ambient
relation is not extensional. No truth information occurs in this bound. -/
def Box (r : α → α → Prop) (n V F B : α) :=
  ∀ p s, r p F → Maps r s n V → ∃ w, r w B ∧ Pair r w p s

def Done (r : α → α → Prop) (n V F p : α) :=
  ∃ D S, Partial r n V F D S ∧ r p D

def Collected (r : α → α → Prop) (n V F p s : α) :=
  r p F ∧ Maps r s n V ∧
    ∃ D S, Partial r n V F D S ∧ r p D ∧ Entry r S p s

def Extension (r : α → α → Prop) (n V F S p q s : α) :=
  r q F ∧ Maps r s n V ∧ (Entry r S q s ∨
    (q = p ∧ Clause.Each fun c => c.Valid r n F p → c.Value r n V S s))

theorem boxOfRows (rows : G.Rows r) (tuples : G.Row r (fun s => Maps r s n V)) (F : α) :
    ∃ B, Box r n V F B := by
  obtain ⟨A,allMaps⟩ := tuples
  obtain ⟨C,hf,ha,tr⟩ := rows.common F A
  obtain ⟨B,box⟩ := rows.box C
  exact ⟨B,fun p s hp hs => box p s (tr F hf p hp) (tr A ha s ((allMaps s).mpr hs))⟩

/-- The selected row has no members other than actual pairs. -/
theorem Box.select (box : Box r n V F B) {R : α → α → Prop}
    (small : ∀ p s, R p s → r p F ∧ Maps r s n V)
    (cut : G.Slice r (G.Scan r R)) :
    ∃ S, TableDomain r n V F S ∧ ∀ p s, Entry r S p s ↔ R p s := by
  obtain ⟨S,row⟩ := cut B
  refine ⟨S,?_,?_⟩
  · intro w hw
    obtain ⟨p,s,h,pair⟩ := ((row w).mp hw).2
    exact ⟨p,s,(small p s h).1,(small p s h).2,pair⟩
  · intro p s
    constructor
    · rintro ⟨w,hw,pair⟩
      obtain ⟨q,t,h,other⟩ := ((row w).mp hw).2
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := w) (x := p) (y := s)
        (a := q) (b := t) pair other
      exact h
    · intro h
      obtain ⟨w,hw,pair⟩ := box p s (small p s h).1 (small p s h).2
      exact ⟨w,(row w).mpr ⟨hw,p,s,h,pair⟩,pair⟩

end Table

/-- Five instances of set separation. All parameters are objects of
the interpretation. The clause tests in the last three predicates
expand to fixed conjunctions using `Table.Clause.Each`. -/
structure TableCuts (r : α → α → Prop) (n V F : α) : Prop where
  overlap : ∀ D S E T, G.Row r (fun p => r p F ∧ Table.Overlap r n V D S E T p)
  domain : G.Row r (fun p => r p F ∧ Table.Done r n V F p)
  entries : G.Slice r (G.Scan r (Table.Collected r n V F))
  insert : ∀ D p, G.Row r (fun q => r q F ∧ (r q D ∨ q = p))
  extend : ∀ S p, G.Slice r (G.Scan r (Table.Extension r n V F S p))

namespace Table

theorem collected_same (lang : Language r n F) (cuts : TableCuts r n V F)
    (read : ∀ p s, Entry r S p s ↔ Collected r n V F p s)
    (h : Partial r n V F D T) (hp : r p F) (hd : r p D) :
    Same r n V S T p := by
  intro s hs
  constructor
  · intro e
    obtain ⟨_,_,E,U,g,he,entry⟩ := (read p s).mp e
    have agree := Partial.compatible lang g h (cuts.overlap E U D T)
    exact (agree p hp he hd s hs).mp entry
  · exact fun e => (read p s).mpr ⟨hp,hs,D,T,h,hd,e⟩

theorem collected_partial (lang : Language r n F) (cuts : TableCuts r n V F)
    (domain : ∀ p, r p D ↔ r p F ∧ Done r n V F p)
    (read : ∀ p s, Entry r S p s ↔ Collected r n V F p s) :
    Partial r n V F D S := by
  intro p hd
  obtain ⟨hp,E,T,h,he⟩ := (domain p).mp hd
  apply Clause.each_iff.mpr
  intro c v
  obtain ⟨down,rule⟩ := h.atCode he v
  have same (a : α) (u : c.Uses a) :=
    collected_same lang cuts read h (v.child u) (down a u)
  refine ⟨fun a u => (domain a).mpr ⟨v.child u,E,T,h,down a u⟩,?_⟩
  intro s hs
  exact (collected_same lang cuts read h hp he s hs).trans
    ((rule s hs).trans (c.value_congr hs same).symm)

/-- The new row is evaluated using the old table. Every subformula
read by that evaluation retains its row on all assignments. -/
theorem insert_code (box : Box r n V F B) (cuts : TableCuts r n V F)
    (domain : ∀ p, r p D ↔ r p F ∧ Done r n V F p)
    (read : ∀ p s, Entry r S p s ↔ Collected r n V F p s)
    (partialRow : Partial r n V F D S) (hp : r p F) {c : Clause α}
    (v : c.Valid r n F p) (ready : ∀ a, c.Uses a → r a D) : r p D := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨E,insertion⟩ := cuts.insert D p
  obtain ⟨T,_,readT⟩ := box.select (R := Extension r n V F S p)
    (fun _ _ h => ⟨h.1,h.2.1⟩) (cuts.extend S p)
  have keep (q : α) (hq : r q D) : r q E :=
    (insertion q).mpr ⟨((domain q).mp hq).1,.inl hq⟩
  have same (q : α) (hq : r q D) : Same r n V S T q := by
    intro s hs
    constructor
    · exact fun e => (readT q s).mpr ⟨((domain q).mp hq).1,hs,.inl e⟩
    · intro e
      rcases ((readT q s).mp e).2.2 with prior|extra
      · exact prior
      · exact (missing (extra.1 ▸ hq)).elim
  have newCalc : Partial r n V F E T := by
    intro q hq
    apply Clause.each_iff.mpr
    intro d valid
    rcases ((insertion q).mp hq).2 with old|fresh
    · obtain ⟨down,rule⟩ := partialRow.atCode old valid
      refine ⟨fun a u => keep a (down a u),?_⟩
      intro s hs
      exact (same q old s hs).symm.trans ((rule s hs).trans
        (d.value_congr hs (fun a u => same a (down a u))))
    · subst q
      have equal := valid.unique v
      subst d
      refine ⟨fun a u => keep a (ready a u),?_⟩
      intro s hs
      refine Iff.trans ?_ (c.value_congr hs (fun a u => same a (ready a u)))
      constructor
      · intro e
        rcases ((readT p s).mp e).2.2 with prior|extra
        · obtain ⟨_,_,A,U,h,ha,_⟩ := (read p s).mp prior
          exact (missing ((domain p).mpr ⟨hp,A,U,h,ha⟩)).elim
        · exact Clause.each_iff.mp extra.2 c v
      · intro value
        apply (readT p s).mpr
        refine ⟨hp,hs,.inr ⟨rfl,Clause.each_iff.mpr ?_⟩⟩
        intro k vk
        rw [vk.unique v]
        exact value
  exact missing ((domain p).mpr ⟨hp,E,T,newCalc,(insertion p).mpr ⟨hp,.inr rfl⟩⟩)

/-- Closure of the collected domain includes the two distinct atomic
tags and every internally present instance of the universal constructor. -/
theorem collected_generated (lang : Language r n F) (box : Box r n V F B)
    (cuts : TableCuts r n V F)
    (domain : ∀ p, r p D ↔ r p F ∧ Done r n V F p)
    (read : ∀ p s, Entry r S p s ↔ Collected r n V F p s)
    (partialRow : Partial r n V F D S) : Generated r n D := by
  have sub (a : α) (ha : r a D) := ((domain a).mp ha).1
  have step (p : α) (c : Clause α) (v : c.Valid r n F p)
      (ready : ∀ a, c.Uses a → r a D) :=
    insert_code box cuts domain read partialRow (v.parent lang.1) v ready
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

end Table

theorem fullTableOfBox (lang : Language r n F) (box : Table.Box r n V F B)
    (cuts : TableCuts r n V F) : ∃ S, FullTable r n V F S := by
  obtain ⟨D,domain⟩ := cuts.domain
  obtain ⟨S,typed,read⟩ := box.select (R := Table.Collected r n V F)
    (fun _ _ h => ⟨h.1,h.2.1⟩) cuts.entries
  have partialRow := Table.collected_partial lang cuts domain read
  have gen := Table.collected_generated lang box cuts domain read partialRow
  exact ⟨S,partialRow.complete lang.1 typed (lang.2 D gen)⟩

theorem fullTableOfRows (lang : Language r n F) (rows : G.Rows r)
    (tuples : G.Row r (fun s => Maps r s n V)) (cuts : TableCuts r n V F) :
    ∃ S, FullTable r n V F S := by
  obtain ⟨_,box⟩ := Table.boxOfRows rows tuples F
  exact fullTableOfBox lang box cuts

#print axioms fullTableOfBox
#print axioms fullTableOfRows
end LTF.TOP2
