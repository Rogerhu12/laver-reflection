import LTF.G.UnitCode
import LTF.D.Meaning
import LTF.E.Reading

/-! Decoding the geometry in the true branch of the raw edge on
ordinary trial codes. This interpretation is separate from the PA
proof of the image row. -/
namespace LTF.G.UnitPA.Coded
open Laver Laver.Arith Laver.Columns
open Laver.Certificate (digit)
open D.Internal (read_eval below_eval hit_eval witnesses_eval fixes_eval digit_lt)
open D.Internal.Supply (column adjacent radix)
variable {n : Nat}

private theorem chain {s H : Nat} (T : Col) (ht : T H < s) :
    (∀ i, i < H → T i < T (i+1)) ↔ Good s H T := by
  constructor
  · intro step
    refine ⟨ht,fun i j h b => ?_⟩
    induction j with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ j ih =>
      have last := step j b
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact Nat.lt_trans (ih h (Nat.le_of_succ_le b)) last
      · exact h.symm ▸ last
  · exact fun g i hi => g.strict _ _ (Nat.lt_succ_self _) hi

theorem column_eval (ρ : Env n) (s H U : Term n) (hs : 0 < s.eval ρ) :
    (column H s U).eval ρ ↔ Good (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (U.eval ρ)) := by
  rw [← chain _ (digit_lt hs _ _)]
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [column, below_eval, adjacent, Form.eval_ex, Form.eval_and, read_eval,
      Form.eval, Term.eval_lift, Laver.Arith.next, Term.eval]
  apply forall_congr'
  intro i
  refine imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem edge_eval (ρ : Env n) (s H M U V : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    (edgeF s H M U V).eval ρ ↔ Edge (s.eval ρ) (H.eval ρ)
      (digit (s.eval ρ) (U.eval ρ)) (digit (s.eval ρ) (V.eval ρ)) := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [edgeF, tests, List.foldr, column_eval ρ s H U hs, column_eval ρ s H V hs, D.Internal.Supply.edge, Form.eval_ex,
      Form.eval_and, read_eval, Term.eval_lift, Form.eval, Term.eval, and_true]
  let a := digit (s.eval ρ) (U.eval ρ) 0
  let b := digit (s.eval ρ) (U.eval ρ) (H.eval ρ)
  have w := witnesses_eval (push b (push a ρ)) H.lift.lift s.lift.lift M.lift.lift
    (.var 1) U.lift.lift V.lift.lift
    (by simpa only [Term.eval_lift] using hs) (by simpa only [Term.eval_lift] using hm)
    (by simp only [Term.eval_lift]; rfl)
  simp only [Term.eval_lift] at w
  constructor
  · rintro ⟨good,good',x,y,rfl,rfl,⟨v,rfl,sep⟩,r⟩
    exact ⟨good,good',sep,w.mp r⟩
  · intro h
    exact ⟨h.src,h.dst,a,b,rfl,rfl,⟨_,rfl,h.sep⟩,w.mpr h.atPos⟩

def pathAt (s H S : Nat) (j : Nat) : Col :=
  digit s (digit (s^(H+1)) S j)

private theorem at0 (ρ : Env n) (a : Nat) : push a ρ 0 = a := rfl
private theorem at1 (ρ : Env n) (a b : Nat) : push b (push a ρ) 1 = a := rfl
private theorem at2 (ρ : Env n) (a b c : Nat) : push c (push b (push a ρ)) 2 = a := rfl

theorem walk_eval (ρ : Env n) (s H M S C T : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    (walk s H M S C T).eval ρ ↔
      let f := pathAt (s.eval ρ) (H.eval ρ) (S.eval ρ)
      Edge (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (C.eval ρ)) (f 0) ∧
      (∀ i, i < 144 → Edge (s.eval ρ) (H.eval ρ) (f i) (f (i+1))) ∧
      f 144 (H.eval ρ) < digit (s.eval ρ) (T.eval ρ) 2 := by
  have pos : 0 < (radix s H).eval ρ := Nat.pow_pos hs
  simp (disch := (first | assumption | simp only [Term.eval_lift]; assumption)) only
    [walk, tests, List.foldr, below_eval, adjacent, Form.eval_and, Form.eval_ex,
      read_eval, edge_eval, at0, at1, at2, Term.eval_lift, Laver.Arith.next, Term.eval, Form.eval, and_true]
  constructor
  · rintro ⟨⟨v,rfl,init⟩,step,⟨u,b,c,rfl,rfl,rfl,last⟩⟩
    refine ⟨init,?_,last⟩
    intro i hi
    obtain ⟨u,v,rfl,rfl,e⟩ := step i hi
    exact e
  · rintro ⟨init,step,last⟩
    exact ⟨⟨_,rfl,init⟩,fun i hi => ⟨_,_,rfl,rfl,step i hi⟩,
      ⟨_,_,_,rfl,rfl,rfl,last⟩⟩

theorem moved_eval (ρ : Env n) (s M w U V : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hw : w.eval ρ < 2^s.eval ρ) :
    (movedPrefix s M w U V).eval ρ ↔
      ∀ i, i ≤ 5 → act (s.eval ρ) (w.eval ρ) (digit (s.eval ρ) (U.eval ρ) i) =
        digit (s.eval ρ) (V.eval ρ) i := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [movedPrefix, below_eval, hit_eval, Term.eval_lift, Term.eval]
  exact ⟨fun h i hi => h i (Nat.lt_succ_of_le hi),
    fun h i hi => h i (Nat.le_of_lt_succ hi)⟩

theorem same_eval (ρ : Env n) (s U V : Term n) (hs : 0 < s.eval ρ) :
    (samePrefix s U V).eval ρ ↔
      ∀ i, i ≤ 1 → digit (s.eval ρ) (U.eval ρ) i = digit (s.eval ρ) (V.eval ρ) i := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [samePrefix, below_eval, Form.eval_ex, Form.eval_and, read_eval, Term.eval_lift, Term.eval]
  constructor
  · intro h i hi
    obtain ⟨x,a,b⟩ := h i (Nat.lt_succ_of_le hi)
    exact a.trans b.symm
  · exact fun h i hi => ⟨_,h i (Nat.le_of_lt_succ hi),rfl⟩

private theorem base_fix (ρ : Env n) (s H M B w : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hw : w.eval ρ < 2^s.eval ρ) :
    (Form.ex (.and (D.Internal.readF s.lift B.lift H.lift (.var 0))
      (D.Internal.fixesF s.lift M.lift w.lift (Laver.Arith.next (.var 0))))).eval ρ ↔
      Fix (s.eval ρ) (w.eval ρ) (digit (s.eval ρ) (B.eval ρ) (H.eval ρ)+1) := by
  let a := digit (s.eval ρ) (B.eval ρ) (H.eval ρ)
  have t := fixes_eval (push a ρ) s.lift M.lift w.lift (Laver.Arith.next (.var 0))
    (by simpa only [Term.eval_lift] using hs) (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hw)
    (by rw [Term.eval_lift]; exact digit_lt hs _ _)
  simp only [Term.eval_lift] at t
  simp (disch := (simp only [Term.eval_lift] <;> assumption)) only
    [Form.eval_ex, Form.eval_and, read_eval, Term.eval_lift, Term.eval, at0]
  constructor
  · rintro ⟨v,rfl,h⟩
    exact t.mp h
  · exact fun h => ⟨a,rfl,t.mpr h⟩

/-- Geometry for any payload, in particular the constant-test record.
All columns are decoded in the same radix and use the same table. -/
theorem visit_eval {D : Type} (p : D) (P : Nat) (ρ : Env n)
    (s H M B O PO cut T w A C S : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : cut.eval ρ ≤ s.eval ρ) :
    (visitTest s H M B O PO cut T w A C S).eval ρ ↔
      let col := fun t : Term n => digit (s.eval ρ) (t.eval ρ)
      E.Visit (s.eval ρ) (H.eval ρ) 5 144 (col B)
        ⟨col O,col PO,P,p,cut.eval ρ⟩ (col T) (w.eval ρ) (col A) (col C)
        (pathAt (s.eval ρ) (H.eval ρ) (S.eval ρ)) := by
  simp only [visitTest, tests, List.foldr, Form.eval_and, Form.eval, Term.eval, and_true]
  by_cases hw : w.eval ρ < 2^s.eval ρ
  · rw [base_fix _ _ _ _ _ _ hs hm hw, fixes_eval _ _ _ _ _ hs hm hw hc,
      edge_eval _ _ _ _ _ _ hs hm, edge_eval _ _ _ _ _ _ hs hm,
      walk_eval _ _ _ _ _ _ _ hs hm, moved_eval _ _ _ _ _ _ hs hm hw,
      moved_eval _ _ _ _ _ _ hs hm hw, same_eval _ _ _ _ hs]
    constructor
    · rintro ⟨small,base,fix,first,old,⟨skip,edges,last⟩,left,right,head⟩
      exact ⟨⟨small,base⟩,fix,first,old,skip,edges,last,left,right,head⟩
    · intro v
      exact ⟨v.row.small,v.row.fix,v.fix,v.base,v.old,⟨v.skip,v.edges,v.last⟩,
        v.left,v.right,v.head⟩
  · exact ⟨fun h => (hw h.1).elim,fun v => (hw v.row.small).elim⟩

#check visit_eval
#print axioms visit_eval
end LTF.G.UnitPA.Coded
