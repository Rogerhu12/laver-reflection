import LTF.E.InternalFields
import LTF.E.Product
import LTF.I.Consequence

/-! Transport the two low cells from the scope to the next column
and identify the range of the particular descriptor in the query. -/
namespace LTF.E.Coded.PAQuery
open Laver.Arith (Form Term Proof Context)
open LTF.A.Model
open LTF.I
open LTF.D.Internal.Supply (trial5 slots)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {n : Nat}

def RangeM (d : Data M) (x y : M) :=
  ∃ v, HeadM d.s d.H d.X (num 1) v ∧ ∃ p, (∃ t, d.left = pair p t) ∧
    (x ≠ d.left → BelowM x p) ∧ BelowM y v

theorem sat_col (ρ : Fin n → M) (d : Data (Term n)) (i : Term n) (p : Form (n+1)) :
    sat ρ (colAt d i p) ↔ ∃ u, Digit (pow (val ρ d.s) (S (val ρ d.H)))
      (val ρ d.X) (val ρ i) u ∧ sat (ext u ρ) p := by
  simp only [colAt,sat_ex,sat_and,sat_read,D.Internal.Supply.radix,
    Laver.Arith.next,val_lift,val] <;> rfl

theorem sat_head (ρ : Fin n → M) (d : Data (Term n)) (i : Term n) (p : Form (n+1)) :
    sat ρ (headAt d i p) ↔ ∃ v, HeadM (val ρ d.s) (val ρ d.H)
      (val ρ d.X) (val ρ i) v ∧ sat (ext v ρ) p := by
  simp only [headAt,sat_ex,sat_and,sat_col,sat_read,Data.up,Data.map,
    val_lift,val] <;> rfl

theorem sat_range (ρ : Fin n → M) (d : Data (Term n)) (x y : Term n) :
    sat ρ (rangeF d x y) ↔ RangeM (d.map (val ρ)) (val ρ x) (val ρ y) := by
  simp only [rangeF,sat_head,sat_ex,sat_and,first,sat_belowF,sat,
    D.Internal.consT,val_lift,val] <;> rfl

def env (ρ : Fin 8 → M) (z k x y : M) := ext y (ext x (ext k (ext z ρ)))
def short (ρ : Fin 8 → M) (k x y : M) := ext y (ext x (ext k ρ))

theorem splitEnv (τ : Fin 12 → M) : ∃ ρ z k x y, τ = env ρ z k x y := by
  refine ⟨fun i => τ i.succ.succ.succ.succ,τ 3,τ 2,τ 1,τ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem insert (ρ : Fin 8 → M) (z k x y : M) (p : Form 11) :
    sat (env ρ z k x y) (Query.insertRecord (n := 8) p) ↔ sat (short ρ k x y) p := by
  rw [Query.insertRecord,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem tailCtx {p : Form n} {Γ : Context n} {ρ : Fin n → M}
    (h : SatCtx ρ (p :: Γ)) : SatCtx ρ Γ :=
  fun q hq => h q (.tail _ hq)

def distM : M := mul (num 8) (add (mul (num 2) (num 8)) (num 2))
def stop (k : M) := add (add (add (S k) distM) (num 3)) (add (num 8) (num 2))
def answerM (k : M) := add (add (S k) distM) (num 2)

structure Scope (d : Data M) (len k x y : M) : Prop where
  lo : le (num 165) k
  hi : le (stop k) len
  low : LegalM d k x y
  range : RangeM d x y

variable [IsPA M]

theorem Scope.before {d : Data M} {l k x y : M} (h : Scope d l k x y) : lt k l :=
  lt_of_lt_of_le (lt_succ_self k) (le_trans (le_add_right _ distM)
    (le_trans (le_add_right _ (num 3))
      (le_trans (le_add_right _ (add (num 8) (num 2))) h.hi)))

theorem getScope (ρ : Fin 8 → M) {d : Data M} (r : ρ 3 = pack d)
    (k x y : M) (h : sat (short ρ k x y) restriction.scope) :
    Scope d (S (ρ 4)) k x y := by
  let τ := short ρ k x y
  change sat τ queryScope at h
  rw [queryScope,sat_and,sat_lookup (d := d) τ (.var 6) _ r,sat_and,
    sat_legal,sat_range] at h
  have t := (sat_and ..).mp h.1
  exact ⟨le_of_not_lt t.1,le_of_not_lt t.2,h.2.1,h.2.2⟩

theorem inspect {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift)
    (ρ : Fin 8 → M) (z k x y : M)
    (h : SatCtx (env ρ z k x y) (restriction.timed Γ)) :
    ∃ σ, sat σ slots.checked ∧ ρ 3 = pack (input σ) ∧ z = descriptor (input σ) ∧
      Scope (input σ) (S (val σ slots.count)) k x y := by
  have q : SatCtx (env ρ z k x y) (restriction.queryCtx Γ) := tailCtx h
  have p := (insert ρ z k x y restriction.scope).mp (q _ (.head _))
  have b : SatCtx (ext z ρ) (record :: Laver.Arith.raiseCtx Γ) :=
    (raise_iff k).mp ((raise_iff x).mp ((raise_iff y).mp (tailCtx q)))
  have t := soundCtx tr ρ ((raise_iff z).mp (tailCtx b))
  obtain ⟨σ,hσ,r,l⟩ := openTrial8 ρ t
  refine ⟨σ,hσ,r,(fixed ρ r z).mp (b _ (.head _)),?_⟩
  rw [← l]
  exact getScope ρ r k x y p

theorem usingFixed (ρ : Fin 8 → M) {d : Data M} (r : ρ 3 = pack d)
    (k x y i : M) (p : Form 21) :
    sat (ext i (env ρ (descriptor d) k x y)) (usingZ p) ↔
      sat (bind d (ext i (env ρ (descriptor d) k x y))) p := by
  rw [usingZ,sat_lookup (d := d) (ext i (env ρ (descriptor d) k x y)) (.var 8) _ r,sat_and]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem getInputs (ρ : Fin 8 → M) {d : Data M} (r : ρ 3 = pack d)
    (k x y : M) (lo : LegalM d k x y) (rg : RangeM d x y) (g : LegalM d (S k) x y) :
    sat (env ρ (descriptor d) k x y) restriction.inputs := by
  rw [Query.inputs,sat_and,insert,sat_and]
  refine ⟨?_,?_,?_⟩
  · change sat _ (lookup (.var 6) (legal (fields 11) (.var 10) (.var 9) (.var 8)))
    rw [sat_lookup (d := d) (short ρ k x y) (.var 6) _ r,sat_legal]
    exact lo
  · change sat _ domain
    rw [domain,sat_lookup (d := d) (env ρ (descriptor d) k x y) (.var 7) _ r,sat_and,sat_range]
    exact ⟨rfl,rg⟩
  · rw [sat_inst]
    change sat (ext (S k) (env ρ (descriptor d) k x y)) gate
    rw [gate,usingFixed ρ r,sat_legal]
    exact g

theorem domainOfTrial {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift) :
    restriction.Domain Γ := by
  apply consequence
  intro M _ _ τ h
  obtain ⟨ρ,z,k,x,y,rfl⟩ := splitEnv τ
  obtain ⟨σ,hσ,r,rfl,q⟩ := inspect tr ρ z k x y h
  exact getInputs ρ r k x y q.low q.range (legalNextM σ slots k x y hσ q.before q.low)

end LTF.E.Coded.PAQuery
