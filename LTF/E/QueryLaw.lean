import LTF.E.QueryModel

/-! Interpretation of the restriction law, with a single initial record. -/
namespace LTF.E.Coded
open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (num var)
open LTF.I
set_option maxRecDepth 4096

variable {p len : Nat} {u : Fin 6 → Nat} {d : Data Nat} {a b : Cell} {n : Nat}

theorem legal_eval (ρ : Env n) (f : Data (Term n)) (k x y : Term n)
    (hs : 0 < f.s.eval ρ) :
    (legal f k x y).eval ρ ↔
      (∃ a, x.eval ρ = encode a ∧ a.Valid (f.ev ρ).floor ((f.ev ρ).path (k.eval ρ) 0)) ∧
      (∃ b, y.eval ρ = encode b ∧ b.Valid (f.ev ρ).floor ((f.ev ρ).path (k.eval ρ) 0)) := by
  rw [legal, coord_eval _ _ _ _ _ hs, headAt_eval _ _ _ _
    (by simpa only [Data.up,Data.map,Term.eval_lift] using hs), up_ev, Term.eval_lift,
    Form.eval_and,valid_eval',valid_eval']
  simp only [Term.eval_lift]
  rfl

def args (ρ : Env 8) (Z k x y : Nat) := push y (push x (push k (push Z ρ)))

theorem using_eval (ρ : Env 8) (r : ρ 3 = d.trialCode) (k x y i : Nat) (q : Form 21) :
    (usingZ q).eval (push i (args ρ d.recordCode k x y)) ↔
      q.eval (d.env (push i (args ρ d.recordCode k x y))) := by
  rw [usingZ, lookup_eval (d := d) (push i (args ρ d.recordCode k x y)) (var 8) _ r,Form.eval_and]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

namespace Input
variable (t : Input d len p u)
include t

theorem guard (ρ : Env 8) (r : ρ 3 = d.trialCode) (k i : Nat)
    (ha : a.Valid d.floor (d.path i 0)) (hb : b.Valid d.floor (d.path i 0)) :
    restriction.guardAt.eval (push i (args ρ d.recordCode k (encode a) (encode b))) ↔
      a.move d.s d.P = b := by
  let σ := d.env (push i (args ρ d.recordCode k (encode a) (encode b)))
  change (Form.and gate compareAt).eval _ ↔ _
  rw [Form.eval_and,gate,using_eval ρ r,compareAt,using_eval ρ r]
  have ht := D.Internal.digit_lt t.level (d.block i) 0
  have h : (legal (fields 13) (var 8) (var 10) (var 9)).eval σ :=
    (legal_eval σ (fields 13) (var 8) (var 10) (var 9) t.level).mpr ⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩
  rw [and_iff_right h]
  exact moves_eval (h := d.floor) σ _ _ _ _ _ (a := a) (b := b)
    t.level t.valid t.chain.row rfl rfl (ha.raise (Nat.le_of_lt ht)) (hb.raise (Nat.le_of_lt ht))

theorem read (ρ : Env 8) (r : ρ 3 = d.trialCode) (fit : 4 ≤ len) (k i : Nat)
    (ha : a.Valid d.floor (d.path i 0)) (hb : b.Valid d.floor (d.path i 0)) :
    restriction.readAt.eval (push i (args ρ d.recordCode k (encode a) (encode b))) ↔
      cellMember d.s d.H d.base (d.binary (.pos p u)) a b (d.path i) := by
  let σ := d.env (push i (args ρ d.recordCode k (encode a) (encode b)))
  change readAt.eval _ ↔ _
  rw [readAt,using_eval ρ r]
  exact t.mem σ (fields 13) (var 8) (var 10) (var 9) rfl fit rfl rfl ha hb

theorem scope (ρ : Env 8) (r : ρ 3 = d.trialCode) (l : ρ 4 + 1 = len) (k x y : Nat) :
    restriction.scope.eval (push y (push x (push k ρ))) ↔
      165 ≤ k ∧ k+158 ≤ len ∧ ∃ a b : Cell, x = encode a ∧ y = encode b ∧
        a.Valid d.floor (d.path k 0) ∧ b.Valid d.floor (d.path k 0) ∧
        a.AtMost (.pos p u) ∧ b.Below d.limit := by
  let σ := d.env (push y (push x (push k ρ)))
  have h : window.eval (push y (push x (push k ρ))) ↔ 165 ≤ k ∧ k+158 ≤ len := by
    simp only [window,Form.eval_and,Form.eval,Query.lastIndex_eval,Term.eval_lift,Nat.not_lt]
    rw [← l]
    rfl
  change queryScope.eval _ ↔ _
  rw [queryScope,Form.eval_and,h,lookup_eval (d := d) (push y (push x (push k ρ))) (var 6) _ r,Form.eval_and,
    legal_eval σ (fields 11) (var 10) (var 9) (var 8) t.level]
  constructor
  · rintro ⟨⟨hk,hl⟩,⟨⟨a,hx,ha⟩,⟨b,hy,hb⟩⟩,hr⟩
    exact ⟨hk,hl,a,b,hx,hy,ha,hb,(range_eval σ (fields 11) (var 9) (var 8)
      t.level t.left hx hy).mp hr⟩
  · rintro ⟨hk,hl,a,b,hx,hy,ha,hb,hr⟩
    exact ⟨⟨hk,hl⟩,⟨⟨a,hx,ha⟩,⟨b,hy,hb⟩⟩,(range_eval σ (fields 11) (var 9) (var 8)
      t.level t.left hx hy).mpr hr⟩

theorem law (ρ : Env 8) (r : ρ 3 = d.trialCode) (l : ρ 4 + 1 = len) :
    restriction.law.eval ρ := by
  rw [Query.law_eval]
  refine ⟨d.recordCode,(record_exact ρ _ r).mpr rfl,?_⟩
  intro k x y hs
  obtain ⟨hk,hl,a,b,rfl,rfl,ha,hb,ax,by'⟩ := (t.scope ρ r l k x y).mp hs
  have step := (t.chain.edges k (by omega)).before (Nat.zero_le _) (Nat.zero_le _)
  have later := (Edge.along t.chain.edges (show k < k+147 by omega) (by omega)).before
    (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨z,hc,hz,_,ans⟩ := trialGraph t.chain t.height (by omega) t.small
  have ez : z = d.binary (.pos p u) := by cases z; cases hz; cases hc; rfl
  subst z
  exact (t.read ρ r (by omega) k (k+147) (ha.raise (Nat.le_of_lt later))
    (hb.raise (Nat.le_of_lt later))).trans ((ans k hk hl a b ha hb).trans
      ((show (a.AtMost (.pos p u) ∧ b.Below d.limit ∧ a.move d.s d.P = b) ↔
        a.move d.s d.P = b from ⟨fun h => h.2.2, fun h => ⟨ax,by',h⟩⟩).trans
      (t.guard ρ r k (k+1) (ha.raise (Nat.le_of_lt step)) (hb.raise (Nat.le_of_lt step))).symm))

end Input
end LTF.E.Coded
