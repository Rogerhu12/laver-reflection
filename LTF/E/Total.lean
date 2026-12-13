import LTF.E.Concrete

/-! Totality and uniqueness on the domain of a cell restriction. -/
namespace LTF.E
open Laver Laver.Columns

variable {s h t u H len P k : Nat} {B : Col} {T : Nat → Col} {x d : Cell}

/-- A later cell in the original lower segment fits already at the first
time. This argument uses only its coordinates. -/
theorem Cell.Valid.restrictTime (hx : x.Valid h t) (hd : d.Valid h u)
    (le : x.AtMost d) : x.Valid h u := by
  rcases le with rfl | lt
  · exact hd
  cases x with
  | bot => trivial
  | pos p f =>
    cases d with
    | bot => exact False.elim lt
    | pos q g =>
      have hu := hd.marker_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hd.2.2.2)
      exact ⟨hx.1,hx.2.1,hx.2.2.1,Nat.lt_trans lt hu⟩

/-- The image is valid even at the marker of the anchor, so it is valid
at the current column and lies strictly below the anchor. -/
theorem trialImage (sy : Sync s H len B P T)
    (hd : d.Valid (B H+1) (T 0 0)) (hk : 1 < k) (kl : k ≤ len)
    (hx : x.Valid (B H+1) (T k 0)) (le : x.AtMost d) :
    (x.move s P).Valid (B H+1) (T k 0) ∧
    (x.move s P).Below (.pos (T 1 0) (anchor T)) := by
  have first := sy.edges 0 (by omega)
  have img : (x.move s P).Valid (B H+1) (T 1 0) :=
    (hx.restrictTime hd le).move (Nat.le_of_lt (first.src.lt (Nat.zero_le _)))
      (Nat.le_of_eq (congrFun (sy.move 0 (by omega)) 0)) (first.dst.lt (Nat.zero_le _))
  have later := (Edge.along sy.edges hk kl).before (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨img.raise (Nat.le_of_lt later),img.below _⟩

/-- One record works for every allowed column and every domain element.
The output is selected among cells at the input time, even though the
membership test itself is taken at a later column. -/
theorem trialRestriction (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 323 ≤ len)
    (hd : d.Valid (B H+1) (T 0 0)) :
    ∃ z : Binary GraphData, z.cell = Cell.column (anchor T) ∧
      z.src = graphOrigin (afterThree T) P d (T 1 0) (anchor T) ∧
      (∀ k, 165 ≤ k → k ≤ len → cellFull s H B z (T k)) ∧
      ∀ k, 165 ≤ k → k + 158 ≤ len →
      ∀ x : Cell, x.Valid (B H+1) (T k 0) → x.AtMost d →
        (x.move s P).Valid (B H+1) (T k 0) ∧
        (x.move s P).Below (.pos (T 1 0) (anchor T)) ∧
        (∀ y : Cell, y.Valid (B H+1) (T k 0) →
          (cellMember s H B z x y (T (k+147)) ↔ y = x.move s P)) ∧
        ∃ y : Cell, y.Valid (B H+1) (T k 0) ∧ cellMember s H B z x y (T (k+147)) ∧
          ∀ y' : Cell, y'.Valid (B H+1) (T k 0) →
            cellMember s H B z x y' (T (k+147)) → y' = y := by
  obtain ⟨z,zc,zs,qual,ans⟩ := trialGraph sy hH fit hd
  refine ⟨z,zc,zs,qual,?_⟩
  intro k hk kl x hx le
  obtain ⟨ok,below⟩ := trialImage sy hd (by omega) (by omega) hx le
  have spec (y : Cell) (hy : y.Valid (B H+1) (T k 0)) :
      cellMember s H B z x y (T (k+147)) ↔ y = x.move s P := by
    rw [ans k hk kl x y hx hy]
    constructor
    · exact fun p => p.2.2.symm
    · rintro rfl; exact ⟨le,below,rfl⟩
  exact ⟨ok,below,spec,_,ok,(spec _ ok).mpr rfl,fun y hy => (spec y hy).mp⟩

end LTF.E
