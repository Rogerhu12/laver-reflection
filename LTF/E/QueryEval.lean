import LTF.E.RestrictionQuery
import LTF.E.Concrete

/-! Correctness of the query tests on ordinary natural numbers. -/
namespace LTF.E.Coded
open Laver Laver.Arith Laver.Columns
open Laver.Certificate (digit)
open Laver.Arith.Term (num var)
open LTF.D.Internal (read_eval two)
open LTF.D.Internal.Supply (radix)

set_option maxRecDepth 4096
variable {n h : Nat} {a b : Cell}

def Data.ev (d : Data (Term n)) (ρ : Env n) := d.map (fun x => x.eval ρ)

def Data.block (d : Data Nat) := digit (d.s ^ (d.H+1)) d.X
def Data.path (d : Data Nat) (t : Nat) := digit d.s (d.block t)
def Data.base (d : Data Nat) := digit d.s d.B
def Data.floor (d : Data Nat) := d.base d.H + 1
def Data.limit (d : Data Nat) := Cell.pos (d.path 1 0) (anchor d.path)
def Data.binary (d : Data Nat) (u : Cell) : Binary GraphData :=
  ⟨graphOrigin (afterThree d.path) d.P u (d.path 1 0) (anchor d.path),
   Cell.column (anchor d.path)⟩

theorem col_eval (ρ : Env n) (d : Data (Term n)) (t : Term n) (p : Form (n+1))
    (hs : 0 < d.s.eval ρ) :
    (colAt d t p).eval ρ ↔ p.eval (push ((d.ev ρ).block (t.eval ρ)) ρ) := by
  rw [colAt, Form.eval_ex]
  have ht (v : Nat) : 0 < (radix d.s.lift d.H.lift).eval (push v ρ) := by
    simp only [radix,Term.eval,Term.eval_lift]
    exact Nat.pow_pos hs
  simp (disch := apply ht) only [Form.eval_and,read_eval]
  simp only [radix, Laver.Arith.next,
    Term.eval,Term.eval_lift]
  change (∃ v, (d.ev ρ).block (t.eval ρ) = v ∧ p.eval (push v ρ)) ↔ _
  exact ⟨fun ⟨_,e,q⟩ => e.symm ▸ q,fun q => ⟨_,rfl,q⟩⟩

theorem coord_eval (ρ : Env n) (s U i : Term n) (p : Form (n+1)) (hs : 0 < s.eval ρ) :
    (coord s U i p).eval ρ ↔ p.eval (push (digit (s.eval ρ) (U.eval ρ) (i.eval ρ)) ρ) := by
  simp (disch := simpa only [Term.eval_lift] using hs) only
    [coord, Form.eval_ex, Form.eval_and,read_eval,Term.eval_lift,Term.eval]
  change (∃ v, digit (s.eval ρ) (U.eval ρ) (i.eval ρ) = v ∧ p.eval (push v ρ)) ↔ _
  exact ⟨fun ⟨_,e,q⟩ => e.symm ▸ q,fun q => ⟨_,rfl,q⟩⟩

theorem up_ev (ρ : Env n) (d : Data (Term n)) (x : Nat) :
    d.up.ev (push x ρ) = d.ev ρ := by
  simp only [Data.ev, Data.map, Data.up, Term.eval_lift]

theorem headAt_eval (ρ : Env n) (d : Data (Term n)) (t : Term n) (p : Form (n+1))
    (hs : 0 < d.s.eval ρ) :
    (headAt d t p).eval ρ ↔ p.eval (push ((d.ev ρ).path (t.eval ρ) 0) ρ) := by
  have h (v : Nat) : 0 < d.up.s.eval (push v ρ) := by
    simpa only [Data.up,Data.map,Term.eval_lift] using hs
  simp (disch := first | apply h | simpa only [Term.eval_lift] using hs) only
    [headAt,Form.eval_ex,Form.eval_and,col_eval,read_eval,up_ev,Term.eval_lift,Term.eval]
  change (∃ v, (d.ev ρ).path (t.eval ρ) 0 = v ∧ p.eval (push v ρ)) ↔ _
  exact ⟨fun ⟨_,e,q⟩ => e.symm ▸ q,fun q => ⟨_,rfl,q⟩⟩

theorem projected_eval (ρ : Env n) (s M P w x y : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hp : P.eval ρ < 2^s.eval ρ) (hw : w.eval ρ < 2^s.eval ρ)
    (hx : x.eval ρ = encode a) (hy : y.eval ρ = encode b)
    (ha : a.Valid h (s.eval ρ)) (hb : b.Valid h (s.eval ρ)) :
    (projected s M P w x y).eval ρ ↔
      a.move (s.eval ρ) (table (s.eval ρ) (w.eval ρ) (P.eval ρ)) = b := by
  simp only [projected,Form.eval_ex,Form.eval_and,BForm.toForm_correct,cellF_eval,
    Certificate.cell_iff, two,Term.eval,Term.eval_lift, Certificate.valid_unique hs hm hw hp]
  let q := table (s.eval ρ) (w.eval ρ) (P.eval ρ)
  change (∃ i, q = i ∧ (movesF s.lift M.lift (var 0) x.lift y.lift).eval (push i ρ)) ↔ _
  have mv := moves_eval (h := h) (a := a) (b := b) (push q ρ) s.lift M.lift (var 0)
    x.lift y.lift
  simp only [Term.eval_lift,Term.eval] at mv
  have e := mv hs hm (table_lt _ _ _) hx hy ha hb
  constructor
  · rintro ⟨_,rfl,hq⟩
    exact e.mp hq
  · exact fun h => ⟨_,rfl,e.mpr h⟩

theorem seen_eval (ρ : Env n) (s H M B O PO c U P x y : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hc : c.eval ρ ≤ s.eval ρ) (hh : 6 ≤ H.eval ρ) (hp : P.eval ρ < 2^s.eval ρ)
    (hx : x.eval ρ = encode a) (hy : y.eval ρ = encode b)
    (ha : a.Valid h (s.eval ρ)) (hb : b.Valid h (s.eval ρ)) :
    (seen s H M B O PO c U P x y).eval ρ ↔
      ∃ w A C S, Visit (s.eval ρ) (H.eval ρ) 5 144 (digit (s.eval ρ) (B.eval ρ))
        (⟨digit (s.eval ρ) (O.eval ρ),digit (s.eval ρ) (PO.eval ρ),0,(),c.eval ρ⟩ : Source Unit)
        (digit (s.eval ρ) (U.eval ρ)) w A C S ∧
        a.move (s.eval ρ) (table (s.eval ρ) w (P.eval ρ)) = b := by
  rw [seen, Form.eval_ex]
  apply exists_congr
  intro w
  rw [Form.eval_and, visit_eval _ _ _ _ _ _ _ _ _ _
    (by simpa only [Term.eval_lift] using hs) (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hc) (by simpa only [Term.eval_lift] using hh)]
  simp only [Term.eval_lift, Term.eval]
  have move (hw : w < 2^s.eval ρ) :
      (projected s.lift M.lift P.lift (.var 0) x.lift y.lift).eval (push w ρ) ↔
        a.move (s.eval ρ) (table (s.eval ρ) w (P.eval ρ)) = b := by
    have f := projected_eval (h := h) (a := a) (b := b) (push w ρ)
      s.lift M.lift P.lift (var 0) x.lift y.lift
    simp only [Term.eval_lift, Term.eval] at f
    exact f hs hm hp hw hx hy ha hb
  constructor
  · rintro ⟨⟨A,C,S,v⟩,e⟩
    exact ⟨A,C,S,v,(move v.row.small).mp e⟩
  · rintro ⟨A,C,S,v,e⟩
    exact ⟨⟨A,C,S,v⟩,(move v.row.small).mpr e⟩

end LTF.E.Coded
