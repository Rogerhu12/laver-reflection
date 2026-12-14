import LTF.A.DefTerm
import LTF.B.HeadModel
import LTF.I.Translate

/-! Invert a required left premise of the bounded Horn test. All the
tables, bounds and clause assignments live in the same PA model. -/
namespace LTF.LA7
open Laver.Arith (Form Term)
open LTF.A.Model
open LTF.B.Internal
open LTF.B.HeadCheck (satBit table)

variable {M : Type} [Ops M] {n w : Nat}

private theorem satAll (ρ : Fin n → M) (p : Form (n+w)) :
    sat ρ (B.Internal.bind false n w p) ↔
      ∀ v : Fin w → M, sat (A.Model.join ρ v) p := by
  induction w with
  | zero =>
    rw [B.Internal.bind]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [B.Internal.bind, ih]
    simp only [Bool.false_eq_true, ↓reduceIte, sat]
    constructor
    · intro h v
      exact h (fun j => v j.succ) (v 0)
    · intro h v a
      exact h (ext a v)

private theorem valUp (ρ : Fin n → M) (v : Fin w → M) (t : Term n) :
    val (A.Model.join ρ v) (upN w t) = val ρ t := by
  induction w with
  | zero => rfl
  | succ k ih => rw [upN, A.Model.join, val_lift, ih]

private theorem valSlots (ρ : Fin n → M) (v : Fin w → M) :
    (fun i => val (A.Model.join ρ v) (slots n w i)) = v := by
  induction w with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simp only [slots, extend, Fin.cases_succ, bump, A.Model.join, val_lift]
      exact congrFun (ih (fun i => v i.succ)) i

private def Fires (s x : M) (c : Clause) : Prop :=
  ∀ γ : Fin c.arity → M, x = val γ c.head →
    A.Model.bit s (val γ c.lhs) → A.Model.bit s (val γ c.rhs) → A.Model.bit s x

variable [IsPA M]

private theorem satClause (ρ : Fin n → M) (s x : Term n) (c : Clause) :
    sat ρ (Horn.clause c s x) ↔ Fires (val ρ s) (val ρ x) c := by
  simp only [Horn.clause, satAll, Horn.action, sat, satBit, val_sub, valSlots, valUp, Fires]

private theorem satRules (ρ : Fin n → M) (s x : Term n) (cs : List Clause) :
    sat ρ (Horn.rules s x cs) ↔ ∀ c ∈ cs, Fires (val ρ s) (val ρ x) c := by
  induction cs with
  | nil => simp [Horn.rules, sat]
  | cons c cs ih =>
    rw [Horn.rules, sat_and, satClause, ih]
    constructor
    · rintro ⟨ha,hcs⟩ d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ha
      · exact hcs _ hd
    · intro h
      exact ⟨h c (.head _), fun d hd => h d (.tail _ hd)⟩

private def Closed (cs : List Clause) (b s : M) : Prop :=
  A.Model.bit s (num 0) ∧
    ∀ x, (∃ j, b = add x j) → ∀ c ∈ cs, Fires s x c

def Forced (cs : List Clause) (a : M) : Prop :=
  ∃ b, ∀ s, Closed cs b s → A.Model.bit s a

private theorem satClosed (ρ : Fin n → M) (cs : List Clause) (b s : Term n) :
    sat ρ (Horn.closed cs b s) ↔ Closed cs (val ρ b) (val ρ s) := by
  simp only [Horn.closed, sat_and, satBit, satRules, B.Order.le, sat_ex, sat, val_lift, val]
  rfl

theorem satProv (ρ : Fin n → M) (cs : List Clause) (a : Term n) :
    sat ρ (Horn.prov cs a) ↔ Forced cs (val ρ a) := by
  simp only [Horn.prov, sat_ex, Horn.force, sat, satClosed, satBit, val_lift, val]
  rfl

/-- If every way to conclude a nonzero atom requires the same left
premise, forcing the atom forces that premise with the original bound.
Otherwise delete the atom from a closed table missing the premise. -/
theorem requiredLeft {cs : List Clause} {a t : M} (hn : a ≠ num 0)
    (shape : ∀ c ∈ cs, ∀ γ : Fin c.arity → M, a = val γ c.head → val γ c.lhs = t)
    (h : Forced cs a) : Forced cs t := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  intro s hs
  apply Classical.byContradiction
  intro bad
  have hd : Definable (fun j : M => A.Model.bit s j ∧ j ≠ a) :=
    dp_and (dp_bit (dt_const s) (dt_var 0)) (dp_not (dp_eq (dt_var 0) (dt_const a)))
  obtain ⟨u,put,get⟩ := table hd (S b)
  refine (get a (hb u ?_)).2 rfl
  refine ⟨put _ (zero_lt_succ b) ⟨hs.1,Ne.symm hn⟩,?_⟩
  intro x hx c hc γ eq hl hr
  have lexb : le x b := by
    obtain ⟨j,hj⟩ := hx
    rw [hj]
    exact le_add_right _ _
  have left := (get _ hl).1
  refine put x (lt_succ.mpr lexb) ⟨hs.2 x hx c hc γ eq left (get _ hr).1,?_⟩
  intro e
  rw [shape c hc γ (e.symm.trans eq)] at left
  exact bad left

end LTF.LA7
