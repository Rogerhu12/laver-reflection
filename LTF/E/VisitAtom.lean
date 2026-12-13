import LTF.E.Concrete

/-! Eliminate the command guard in the positive atomic reading. The data
of a visit stay existential, with the same record fixed for both inputs. -/
namespace LTF.E.Coded
open Laver Laver.Columns

variable {s H b N w : Nat} {B U A C : Col} {S : Nat → Col}
    {X D : Type} {d : Source D}

/-- A visit depends on the two prefixes and cut alone. The old row and
parameter are used separately for computing the arguments to the test. -/
theorem visit_iff_unit :
    Visit s H b N B d U w A C S ↔
    Visit s H b N B (⟨d.O, d.PO, 0, (), d.c⟩ : Source Unit) U w A C S := by
  constructor <;> intro v <;>
    exact ⟨v.row, v.fix, v.base, v.old, v.skip, v.edges, v.last, v.left, v.right, v.head⟩

/-- For an invariant atom the double command on its positive test is
equivalent to the atom on any valid prefix of height three. -/
theorem atom_guarded_iff {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {pre : Nat → X → X → Prop} {R : X → X → Prop} {q : D × X × X}
    (a : Atom L pre R) (f : Front s (B H+1) 3 U)
    (hq : (M.prod (L.prod L)).ok (U 0) q) :
    (a.guarded M).pos q U ↔ R q.2.1 q.2.2 := by
  let P := M.prod (L.prod L)
  let t := (topTest P 1).both (a.signs M).hp
  constructor
  · intro k
    apply Classical.byContradiction
    intro hn
    refine t.rejection_test.notReject f hq ?_ k
    intro j hj sj _ _ hit
    have sm := (((f.cut (by decide : 2 ≤ 3)).map sj).lt (Nat.zero_le _))
    exact hn ((a.move hq.2.1 hq.2.2 hj sm).mp hit.2)
  · exact fun e => t.doubleIntro f hq ⟨trivial, e⟩

variable {z : Binary GraphData} {x y : Cell}

/-- On a visit the first argument moves by the lifted row and the
second only extends. The visit supplies both strict time bounds. -/
theorem visit_atom_iff (hH : 3 ≤ H)
    {d : Source GraphData} (hd : Source.Valid (graphSlots s (B H+1)) 5 d)
    (hx : x.Valid (B H+1) (U 0)) (hy : y.Valid (B H+1) (U 0))
    (v : Visit s H 5 N B d U w A C S) :
    ((cellAtom s (B H+1)).guarded (graphSlots s (B H+1))).pos
      ((graphSlots s (B H+1)).push w (S 0 0) d.p,
        x.move s (table s w d.P), y.move s 0) (S 0) ↔
    x.move s (table s w d.P) = y := by
  have f := (frontOf v.run.first).cut hH
  have st := f.lt (Nat.zero_le _)
  have su := Nat.lt_trans v.gap st
  have hp := (graphSlots s (B H+1)).valid hd.param v.row
    (Nat.le_trans (Nat.le_of_eq v.start) (Nat.le_of_lt v.gap)) st
  have hx' := hx.move (Nat.le_of_lt su) (Nat.le_of_lt (v.input hd)) st
  have ey : y.move s 0 = y := hy.fixed fun _ i =>
    act_zero (Nat.le_of_lt (Nat.lt_trans i su))
  rw [ey]
  exact atom_guarded_iff (M := graphSlots s (B H+1))
    (q := ((graphSlots s (B H+1)).push w (S 0 0) d.p, x.move s (table s w d.P), y)) (cellAtom s (B H+1)) f
    ⟨hp, ⟨st,hx'⟩, ⟨st,hy.raise (Nat.le_of_lt v.gap)⟩⟩

theorem cellMember_iff (hH : 3 ≤ H)
    (hd : Source.Valid (graphSlots s (B H+1)) 5 z.src)
    (hx : x.Valid (B H+1) (U 0)) (hy : y.Valid (B H+1) (U 0)) :
    cellMember s H B z x y U ↔ Cell.range s id z.src x y ∧
      ∃ w A C S, Visit s H 5 144 B z.src U w A C S ∧ x.move s (table s w z.src.P) = y := by
  constructor
  · rintro ⟨r, w, A, C, S, v, p⟩
    exact ⟨r, w, A, C, S, v, (visit_atom_iff hH hd hx hy v).mp p⟩
  · rintro ⟨r, w, A, C, S, v, e⟩
    exact ⟨r, w, A, C, S, v, (visit_atom_iff hH hd hx hy v).mpr e⟩

theorem cellMember_iff_unit (hH : 3 ≤ H)
    (hd : Source.Valid (graphSlots s (B H+1)) 5 z.src)
    (hx : x.Valid (B H+1) (U 0)) (hy : y.Valid (B H+1) (U 0)) :
    cellMember s H B z x y U ↔ Cell.range s id z.src x y ∧
      ∃ w A C S,
        Visit s H 5 144 B (⟨z.src.O, z.src.PO, 0, (), z.src.c⟩ : Source Unit) U w A C S ∧
          x.move s (table s w z.src.P) = y := by
  rw [cellMember_iff hH hd hx hy]
  constructor
  · rintro ⟨r, w, A, C, S, v, e⟩
    exact ⟨r, w, A, C, S, visit_iff_unit.mp v, e⟩
  · rintro ⟨r, w, A, C, S, v, e⟩
    exact ⟨r, w, A, C, S, visit_iff_unit.mpr v, e⟩

end LTF.E.Coded
