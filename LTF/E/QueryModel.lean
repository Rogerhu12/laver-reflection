import LTF.E.QueryEval
import LTF.E.VisitAtom

/-! Link the two arithmetic readings to the same finite record. -/
namespace LTF.E.Coded
open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (num var)
open LTF.I

set_option maxRecDepth 4096

variable {n p len : Nat} {u : Fin 6 → Nat} {d : Data Nat} {a b : Cell}

theorem marker (ρ : Env n) (x t : Term n) (hx : x.eval ρ = encode (.pos p u)) :
    (first x t).eval ρ ↔ t.eval ρ = p := by
  simp only [first,Form.eval_ex,Form.eval,D.Internal.consT,
    Term.eval_lift,Term.eval,hx]
  change (∃ v, D.Code.cons p _ = D.Code.cons (t.eval ρ) v) ↔ _
  constructor
  · rintro ⟨v,h⟩
    simpa only [D.Code.hd_cons] using congrArg D.Code.hd h.symm
  · intro e
    rw [e]
    exact ⟨_,rfl⟩

theorem range_eval (ρ : Env n) (f : Data (Term n)) (x y : Term n)
    (hs : 0 < f.s.eval ρ) (hc : f.left.eval ρ = encode (.pos p u))
    (hx : x.eval ρ = encode a) (hy : y.eval ρ = encode b) :
    (rangeF f x y).eval ρ ↔ a.AtMost (.pos p u) ∧ b.Below (f.ev ρ).limit := by
  rw [rangeF, headAt_eval _ _ _ _ hs, Form.eval_ex]
  let m := (f.ev ρ).path 1 0
  have e (z : Nat) := marker (push z (push m ρ)) f.left.lift.lift (var 0)
    (p := p) (u := u) (by simpa only [Term.eval_lift] using hc)
  have i (z : Nat) := below_eval (push z (push m ρ)) x.lift.lift (var 0) (a := a) u
    (by simpa only [Term.eval_lift] using hx)
  have j (z : Nat) := below_eval (push z (push m ρ)) y.lift.lift (var 1) (a := b)
    (anchor (f.ev ρ).path) (by simpa only [Term.eval_lift] using hy)
  change (∃ z, (Form.and _ _).eval (push z (push m ρ))) ↔ _
  simp only [Form.eval_and,e,i,j,Form.eval,Term.eval_lift,Term.eval,hx,hc,encode_inj]
  change (∃ z, z = p ∧ (¬ a = .pos p u → a.Below (.pos z u)) ∧ b.Below (f.ev ρ).limit) ↔ _
  constructor
  · rintro ⟨_,rfl,h,q⟩
    exact ⟨(Classical.em _).imp id h,q⟩
  · exact fun h => ⟨_,rfl,fun ne => h.1.resolve_left ne,h.2⟩

/-- Only finite coordinates and the certificate for the supplied table.
There is no hypothesis about successful visits, guard signs or answers. -/
structure Input (d : Data Nat) (len p : Nat) (u : Fin 6 → Nat) : Prop where
  level : 0 < d.s
  valid : Certificate.Valid (2^d.s) d.M
  height : 6 ≤ d.H
  chain : Sync d.s d.H len d.base d.P d.path
  left : d.left = encode (.pos p u)
  small : (Cell.pos p u).Valid d.floor (d.path 0 0)

namespace Input
variable (t : Input d len p u)
include t

theorem source (fit : 4 ≤ len) :
    Source.Valid (graphSlots d.s d.floor) 5 (d.binary (.pos p u)).src := by
  have dom := trialDomain t.chain t.height (by omega) t.small
  have sy := tailSync t.chain (by omega)
  have hs := (sy.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)
  have hp : (graphSlots d.s d.floor).ok (afterThree d.path 0 0)
      ((), Cell.pos p u, d.limit) :=
    ⟨trivial,⟨hs,dom.small⟩,⟨hs,dom.large⟩⟩
  have h := dom.large.front (Nat.le_of_lt hs)
  exact syncOrigin sy hp
    (Nat.lt_of_le_of_lt (h.mono (Nat.zero_le _) (Nat.le_refl _)) dom.large.2.2.2)
    (by have := t.height; omega) (by omega)

theorem range (fit : 4 ≤ len) :
    Cell.range d.s id (d.binary (.pos p u)).src a b ↔
      a.AtMost (.pos p u) ∧ b.Below d.limit := by
  have dom := trialDomain t.chain t.height (by omega) t.small
  exact Cell.range_iff (t.source fit) rfl rfl dom.below dom.after

theorem mem (ρ : Env n) (f : Data (Term n)) (i x y : Term n)
    (e : f.ev ρ = d) (fit : 4 ≤ len)
    (hx : x.eval ρ = encode a) (hy : y.eval ρ = encode b)
    (ha : a.Valid d.floor (d.path (i.eval ρ) 0)) (hb : b.Valid d.floor (d.path (i.eval ρ) 0)) :
    (membership f i x y).eval ρ ↔
      cellMember d.s d.H d.base (d.binary (.pos p u)) a b (d.path (i.eval ρ)) := by
  subst d
  have hs : 0 < f.s.eval ρ := t.level
  have src := t.source fit
  rw [cellMember_iff_unit (by have := t.height;omega) src ha hb, t.range fit,
    membership, Form.eval_and, range_eval ρ f x y hs t.left hx hy]
  apply and_congr Iff.rfl
  simp (disch := simpa only [Data.up,Data.map,Term.eval_lift] using hs) only
    [col_eval,headAt_eval,up_ev,Term.eval_lift,Term.eval]
  have hc := D.Internal.digit_lt hs ((f.ev ρ).block 2) 0
  have hv := D.Internal.digit_lt hs ((f.ev ρ).block (i.eval ρ)) 0
  let D := f.ev ρ
  let σ := push (D.block (i.eval ρ)) (push (D.path 2 0) (push (D.block 4) (push (D.block 3) ρ)))
  let g := f.up.up.up.up
  have v := seen_eval (h := D.floor) (a := a) (b := b) σ g.s g.H g.M g.B
    (var 3) (var 2) (var 1) (var 0) g.P x.lift.lift.lift.lift y.lift.lift.lift.lift
  simp only [σ,g,Data.up,Data.map,Term.eval_lift,Term.eval] at v
  exact v hs t.valid (Nat.le_of_lt hc) t.height src.row.small hx hy
    (ha.raise (Nat.le_of_lt hv)) (hb.raise (Nat.le_of_lt hv))

end Input
end LTF.E.Coded
