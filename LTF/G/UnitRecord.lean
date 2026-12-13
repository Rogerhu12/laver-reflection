import LTF.E.Concrete

/-! A constant test on the very same two-input geometry used for restrictions.
The reader still has to exhibit a visit. It is evaluated at the answer column. -/
namespace LTF.G.UnitRecord
open Laver Laver.Columns LTF.E

variable {s H len P m : Nat} {B : Col} {T : Nat → Col} {a : Fin 6 → Nat}

theorem truth (s h : Nat) : Atom (Cell.slots s h) (fun _ x y => x = y) (fun _ _ => True) where
  move := fun _ _ _ _ => Iff.rfl
  compare := fun _ _ _ _ _ _ => Iff.rfl

/-- For the constant test, at every legal outer move the inner rejection
fails on the identity move. The input tuple need not be moved back. -/
theorem positive {U : Col} (front : Front s (B H+1) 3 U)
    (v : GraphData × Cell × Cell) :
    ((truth s (B H+1)).guarded (B := B) (H := H) (graphSlots s (B H+1))).pos v U := by
  intro j _ hj _ _ reject
  have small : image s j U 2 < s := (front.map hj).lt (by decide : 2 ≤ 3)
  have zero : act s 0 (image s j U 2) < s := by
    rw [act_zero (Nat.le_of_lt small)]
    exact small
  exact reject 0 (Row.id front.base) zero () trivial ⟨trivial,trivial⟩

/-- The fixed constant reader still checks the two bounds and a geometric
visit of the full specified length at the answer column. -/
theorem member_iff (hH : 3 ≤ H) (z : Binary GraphData) (x y : Cell) (U : Col) :
    (truth s (B H+1)).member (B := B) (H := H) id z x y U ↔
      Cell.range s id z.src x y ∧ ∃ w A C S, Visit s H 5 144 B z.src U w A C S := by
  constructor
  · rintro ⟨inRange,w,A,C,S,visit,_⟩
    exact ⟨inRange,w,A,C,S,visit⟩
  · rintro ⟨inRange,w,A,C,S,visit⟩
    exact ⟨inRange,w,A,C,S,visit,positive ((frontOf visit.run.first).cut hH) _⟩

/-- At this particular source the range check is exactly the bottom
test on the first cell and the marker test on the second. -/
theorem member_origin (hH : 3 ≤ H) {z : Binary GraphData}
    (hz : z.src = graphOrigin T P .bot m a) (gap : m < a 0) (x y : Cell) (U : Col) :
    (truth s (B H+1)).member (B := B) (H := H) id z x y U ↔
      (x = .bot ∧ y.Below (.pos m a)) ∧ ∃ w A C S, Visit s H 5 144 B z.src U w A C S := by
  rw [member_iff hH]
  refine and_congr ?_ Iff.rfl
  rw [hz]
  change (m < a 0 ∧ True ∧ True ∧ (x = .bot ∨ x.Below .bot) ∧ y.Below (.pos m a)) ↔ _
  have low : ¬ x.Below .bot := by cases x <;> exact id
  exact ⟨fun h => ⟨h.2.2.2.1.resolve_right low,h.2.2.2.2⟩,
    fun h => ⟨gap,trivial,trivial,.inl h.1,h.2⟩⟩

/-- Fix the history before any of the times or labels. The zero cell
satisfies the first input bound at every column. -/
theorem row (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 320 ≤ len)
    (dom : Domain s H B P T .bot m a) :
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧ z.src = graphOrigin T P .bot m a ∧
      (∀ k, 162 ≤ k → k ≤ len →
        (truth s (B H+1)).full (B := B) (H := H) id (fun _ _ => True) z (T k)) ∧
      ∀ k, 162 ≤ k → k + 158 ≤ len →
      ∀ y : Cell, y.Valid (B H+1) (T k 0) →
        ((truth s (B H+1)).member (B := B) (H := H) id z .bot y (T (k+147)) ↔
          y.Below (.pos m a)) := by
  obtain ⟨z,zc,zs,q,ans⟩ := atom_record sy hH fit dom Cell.slotsProjection
    (topTest _ 1) (Cell.slotOrder (Nat.succ_pos _)) (fun _ => rfl) (truth _ _)
  refine ⟨z,zc,zs,q,?_⟩
  intro k hk kl y hy
  let L := Cell.slots s (B H+1)
  have hs := (sy.usable k (by omega)).dst.lt (Nat.zero_le _)
  have x₀ : L.ok (T k 0) Cell.bot := ⟨hs,True.intro⟩
  have yy : L.ok (T k 0) y := ⟨hs,hy⟩
  have result := ans k hk kl .bot y x₀ yy trivial trivial
  change (truth s (B H+1)).member (B := B) (H := H) id z .bot (y.move s 0)
      (T (k+147)) ↔ Cell.AtMost .bot .bot ∧ y.Below (.pos m a) ∧ True at result
  rw [show y.move s 0 = y from L.unit yy] at result
  exact result.trans ⟨fun h => h.2.1, fun h => ⟨Or.inl rfl,h,trivial⟩⟩

/-- The visit itself is independent of both input cells. Obtain it by
querying bottom once, then reuse it for the entire raw row. -/
theorem common_visit (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 320 ≤ len)
    (dom : Domain s H B P T .bot m a) :
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧ z.src = graphOrigin T P .bot m a ∧
      (∀ k, 162 ≤ k → k ≤ len →
        (truth s (B H+1)).full (B := B) (H := H) id (fun _ _ => True) z (T k)) ∧
      ∀ k, 162 ≤ k → k + 158 ≤ len →
        (∃ w A C S, Visit s H 5 144 B z.src (T (k+147)) w A C S) ∧
        ∀ x y : Cell,
          ((truth s (B H+1)).member (B := B) (H := H) id z x y (T (k+147)) ↔
            x = .bot ∧ y.Below (.pos m a)) := by
  obtain ⟨z,zc,zs,q,ans⟩ := row sy hH fit dom
  refine ⟨z,zc,zs,q,?_⟩
  intro k hk kl
  have bottom := (ans k hk kl .bot trivial).mpr trivial
  have visit := ((member_iff (s := s) (B := B) (by omega : 3 ≤ H) z .bot .bot (T (k+147))).mp bottom).2
  refine ⟨visit,?_⟩
  intro x y
  exact (member_origin (s := s) (B := B) (by omega : 3 ≤ H) zs dom.large.2.1 x y (T (k+147))).trans
    ⟨And.left,fun ok => ⟨ok,visit⟩⟩

/-- Supply a domain directly from any eligible positive cell. -/
theorem domain (c : (Cell.pos m a).Valid (B H+1) (T 0 0))
    (e : Eligible s (Cell.column a) (T 0)) :
    Domain s H B P T .bot m a :=
  ⟨True.intro,c,True.intro,True.intro,e⟩

#check positive
#print axioms positive
#check member_iff
#print axioms member_iff
#check member_origin
#print axioms member_origin
#check common_visit
#print axioms common_visit
#check row
#print axioms row
end LTF.G.UnitRecord
