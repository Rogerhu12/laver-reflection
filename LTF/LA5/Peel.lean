import LTF.B.HeadModel
import LTF.A.DefTerm
import LTF.I.Translate

/-! Invert the terminal clause of the actual ordinary translation
program by deleting one bit from an arbitrary bounded closed table. -/
namespace LTF.LA5
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal (Clause nodeT upN slots)
open LTF.B.HeadCheck (satBit table nonzero)
open LTF.I.Translate (program)
open LTF.B.Internal.Horn (action clause rules closed force prov)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {M : Type} [Ops M] {n k : Nat}

private theorem bindAt (ρ : Fin n → M) (k : Nat) (p : Form (n+k)) :
    sat ρ (B.Internal.bind false n k p) ↔ ∀ γ : Fin k → M, sat (A.Model.join ρ γ) p := by
  induction k with
  | zero => exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    change sat ρ (B.Internal.bind false n k (.all p)) ↔ _
    rw [ih]
    exact ⟨fun h γ => h (fun j => γ j.succ) (γ 0), fun h γ x => h (ext x γ)⟩

private theorem upAt (ρ : Fin n → M) (γ : Fin k → M) (t : Term n) :
    val (A.Model.join ρ γ) (upN k t) = val ρ t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [upN,A.Model.join,val_lift,ih]

private theorem slotsAt (ρ : Fin n → M) (γ : Fin k → M) :
    (fun i => val (A.Model.join ρ γ) (slots n k i)) = γ := by
  induction k with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change val (ext (γ 0) (A.Model.join ρ (fun l : Fin k => γ l.succ))) (slots n k j).lift = _
      rw [val_lift]
      exact congrFun (ih (fun l => γ l.succ)) j

def Fires (s x : M) (c : Clause) := ∀ γ : Fin c.arity → M,
  x = val γ c.head → bit s (val γ c.lhs) → bit s (val γ c.rhs) → bit s x

variable [IsPA M]

private theorem clauseAt (ρ : Fin n → M) (s x : Term n) (c : Clause) :
    sat ρ (clause c s x) ↔ Fires (val ρ s) (val ρ x) c := by
  rw [clause, bindAt]
  unfold Fires
  apply forall_congr'
  intro γ
  simp only [action, sat, satBit, val_sub, slotsAt, upAt]

private theorem rulesAt (ρ : Fin n → M) (s x : Term n) (cs : List Clause) :
    sat ρ (rules s x cs) ↔ ∀ c ∈ cs, Fires (val ρ s) (val ρ x) c := by
  induction cs with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => Eq.refl (val ρ x)⟩
  | cons c cs ih => rw [rules, sat_and, clauseAt, ih, List.forall_mem_cons]

def Closed (b s : M) := bit s (num 0) ∧ ∀ x, (∃ z, b = add x z) →
  ∀ c ∈ program, Fires s x c

def Prov (x : M) := ∃ b, ∀ s, Closed b s → bit s x

private theorem closedAt (ρ : Fin n → M) (b s : Term n) :
    sat ρ (closed program b s) ↔ Closed (val ρ b) (val ρ s) := by
  simp only [closed, sat_and, satBit, sat, B.Order.le, sat_ex,
    rulesAt, val_lift, val, ext_zero, Closed] <;> rfl

theorem satProv (ρ : Fin n → M) (x : Term n) :
    sat ρ (prov program x) ↔ Prov (val ρ x) := by
  simp only [prov, sat_ex, force, sat, closedAt, satBit, val_lift, val, ext_zero, Prov] <;> rfl

def five (t c p : M) := pair (num 5) (pair t (pair c (pair (num 0) (pair p (num 0)))))
def six (t c p : M) := pair (num 6) (pair (pair t c) (pair p (num 0)))

private theorem headNotSix (i : Nat) (hi : i ≠ 6) (γ : Fin n → M) (xs : List (Term n))
    (t c p : M) : val γ (nodeT i xs) ≠ six t c p := by
  intro h
  have e : (num i : M) = num 6 := (pair_inj h).1
  exact (sound (A.Outer.neNum (x := i) (y := 6) hi) (M := M) Fin.elim0) e

private theorem premise (t c p : M) (a : Clause) (ha : a ∈ program) :
    ∀ γ : Fin a.arity → M, val γ a.head = six t c p → val γ a.lhs = five t c p := by
  simp only [program, I.Translate.terms, I.Translate.formulas, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals intro γ h
  all_goals first
    | exact (headNotSix 3 (by decide) γ _ t c p h).elim
    | exact (headNotSix 4 (by decide) γ _ t c p h).elim
    | exact (headNotSix 5 (by decide) γ _ t c p h).elim
    | skip
  change Fin 10 → M at γ
  change six (γ 5) (γ 0) (γ 3) = six t c p at h
  obtain ⟨ht,hc⟩ := pair_inj (pair_inj (pair_inj h).2).1
  have hp := (pair_inj (pair_inj (pair_inj h).2).2).1
  change five (γ 5) (γ 0) (γ 3) = five t c p
  rw [ht,hc,hp]

/-- Deleting the output preserves closure if its premise is absent.
The input bound works also for the requested premise. -/
theorem peel (t c p : M)
    (h : sat (ext (pair t c) (ext p Fin.elim0)) I.Translate.ordinary) :
    Prov (five t c p) := by
  have hp : Prov (six t c p) :=
    (satProv (ext (pair t c) (ext p Fin.elim0)) (nodeT 6 [.var 0,.var 1])).mp h
  obtain ⟨b,hb⟩ := hp
  refine ⟨b,fun s hs => ?_⟩
  apply Classical.byContradiction
  intro no
  have hd : Definable (fun j => bit s j ∧ j ≠ six t c p) :=
    dp_and (dp_bit (dt_const s) (dt_var 0)) (dp_not (dp_eq (dt_var 0) (dt_const _)))
  obtain ⟨v,put,get⟩ := table hd (S b)
  refine (get _ (hb v ?_)).2 rfl
  constructor
  · exact put _ (zero_lt_succ b) ⟨hs.1, Ne.symm (nonzero _ _)⟩
  · intro x hx a ha γ eq lhs rhs
    have hle : le x b := by
      obtain ⟨z,hz⟩ := hx
      rw [hz]
      exact le_add_right _ _
    apply put x (lt_succ.mpr hle)
    have hl := (get _ lhs).1
    refine ⟨hs.2 x hx a ha γ eq hl (get _ rhs).1,fun same => no ?_⟩
    rw [← premise t c p a ha γ (eq.symm.trans same)]
    exact hl

end LTF.LA5
