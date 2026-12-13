import LTF.A.Outer

/-! Arbitrary models of the *shared* PA. No well-foundedness assumption. -/
namespace LTF.A.Model
open Laver.Arith (Term Form Peano)
class Ops (M : Type) where
  num : Nat → M
  add : M → M → M
  mul : M → M → M
  pow : M → M → M
  lt : M → M → Prop

export Ops (num add mul pow lt)

variable {M : Type} [Ops M] {n m : Nat}

def ext (x : M) (ρ : Fin n → M) : Fin (n+1) → M := fun i => Fin.cases x ρ i

def val (ρ : Fin n → M) : Term n → M
  | .var i => ρ i
  | .num i => num i
  | .add x y => add (val ρ x) (val ρ y)
  | .mul x y => mul (val ρ x) (val ρ y)
  | .pow x y => pow (val ρ x) (val ρ y)

def sat {n : Nat} (ρ : Fin n → M) : Form n → Prop
  | .eq x y => val ρ x = val ρ y
  | .lt x y => lt (val ρ x) (val ρ y)
  | .neg p => ¬sat ρ p
  | .imp p q => sat ρ p → sat ρ q
  | .all p => ∀ x, sat (ext x ρ) p

class IsPA (M : Type) [Ops M] : Prop where
  ax : ∀ {n} {p : Form n}, Peano p → ∀ ρ : Fin n → M, sat ρ p

def Valid (p : Form 0) : Prop := ∀ (M : Type) [_o : Ops M] [_h : IsPA M],
    sat (M:=M) Fin.elim0 p

def S (x : M) := add x (num 1)
def pair (x y : M) := mul (pow (num 2) x) (S (mul (num 2) y))
def bit (s i : M) := ∃ q, lt q (S s) ∧ ∃ r, lt r (pow (num 2) i) ∧ s = add (pair i q) r
def mark (s c a : M) := bit s (pair c a)
def node (k : Nat) (x y : M) := pair (num k) (pair x y)
open Laver.Arith (Proof Context raiseCtx)
omit [Ops M] in
@[simp] theorem ext_zero (x : M) (ρ : Fin n → M) : ext x ρ 0 = x := rfl
omit [Ops M] in
@[simp] theorem ext_succ (x : M) (ρ : Fin n → M) (i : Fin n) : ext x ρ i.succ = ρ i := rfl

@[simp] theorem val_lift (ρ : Fin n → M) (x : M) (t : Term n) :
    val (ext x ρ) t.lift = val ρ t := by
  induction t <;> simp_all [Term.lift,val]
@[simp] theorem val_sub (ρ : Fin m → M) (s : Laver.Arith.Sub n m) (t : Term n) :
    val ρ (t.sub s) = val (fun i => val ρ (s i)) t := by
  induction t <;> simp_all [Term.sub,val]
@[simp] theorem sat_sub (ρ : Fin m → M) (s : Laver.Arith.Sub n m) (p : Form n) :
    sat ρ (p.sub s) ↔ sat (fun i => val ρ (s i)) p := by
  induction p generalizing m with
  | all p ih =>
    rw [Form.sub,sat,sat]
    apply forall_congr'
    intro x
    rw [ih]
    have e : (fun i => val (ext x ρ) (s.up i)) = ext x (fun i => val ρ (s i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact val_lift ρ x (s j)
    rw [e]
  | _ => simp_all [Form.sub,sat]
@[simp] theorem sat_lift (ρ : Fin n → M) (x : M) (p : Form n) :
    sat (ext x ρ) p.lift ↔ sat ρ p := by rw [Form.lift,sat_sub]; rfl
@[simp] theorem sat_inst (ρ : Fin n → M) (t : Term n) (p : Form (n+1)) :
    sat ρ (p.inst t) ↔ sat (ext (val ρ t) ρ) p := by
  rw [Form.inst,sat_sub]
  have e : (fun i => val ρ (Laver.Arith.Sub.plug t i)) = ext (val ρ t) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e]

@[simp] theorem sat_and (ρ : Fin n → M) (p q : Form n) :
    sat ρ (.and p q) ↔ sat ρ p ∧ sat ρ q := by simp [Form.and,sat]
@[simp] theorem sat_ex (ρ : Fin n → M) (p : Form (n+1)) :
    sat ρ (.ex p) ↔ ∃ x, sat (ext x ρ) p := by simp [Form.ex,sat]
@[simp] theorem sat_iff (ρ : Fin n → M) (p q : Form n) :
    sat ρ (.iff p q) ↔ (sat ρ p ↔ sat ρ q) := by
  rw [Form.iff,sat_and,sat,sat]
  exact iff_iff_implies_and_implies.symm

def SatCtx (ρ : Fin n → M) (Γ : Context n) : Prop := ∀ p ∈ Γ, sat ρ p
theorem SatCtx.cons {ρ : Fin n → M} {Γ : Context n} {p : Form n}
    (h : SatCtx ρ Γ) (e : sat ρ p) : SatCtx ρ (p::Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact e
  · exact h _ hq

theorem raise_iff {ρ : Fin n → M} {Γ : Context n} (x : M) :
    SatCtx (ext x ρ) (raiseCtx Γ) ↔ SatCtx ρ Γ := by
  constructor
  · intro h p hp
    exact (sat_lift ..).mp (h _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (sat_lift ..).mpr (h q hq)

variable [IsPA M]
theorem soundCtx {Γ : Context n} {p : Form n} (d : Proof Γ p)
    (ρ : Fin n → M) (h : SatCtx ρ Γ) : sat ρ p := by
  induction d with
  | hyp hp => exact h _ hp
  | base hp => exact IsPA.ax hp ρ
  | weak _ le ih => exact ih ρ (fun x hx => h _ (le x hx))
  | intro _ ih => exact fun hp => ih ρ (h.cons hp)
  | mp _ _ ih jh => exact ih ρ h (jh ρ h)
  | pair _ _ ih jh => exact (sat_and ..).mpr ⟨ih ρ h,jh ρ h⟩
  | fst _ ih => exact ((sat_and ..).mp (ih ρ h)).1
  | snd _ ih => exact ((sat_and ..).mp (ih ρ h)).2
  | reductio _ _ ih jh =>
    apply Classical.byContradiction
    intro hp
    rename_i n Γ p q _ _
    have hh := h.cons (p:=.neg p) hp
    exact jh ρ hh (ih ρ hh)
  | negI _ _ ih jh =>
    intro hp
    exact jh ρ (h.cons hp) (ih ρ (h.cons hp))
  | gen _ ih => exact fun x => ih _ ((raise_iff x).mpr h)
  | spec _ t ih => exact (sat_inst ..).mpr (ih ρ h (val ρ t))
  | fresh _ ih =>
    rename_i k Γ p _
    let η : Fin k → M := fun i => ρ i.succ
    have e : ρ = ext (ρ 0) η := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [e] at h ⊢
    exact ih η ((raise_iff _).mp h) _
  | exI t _ ih => exact (sat_ex ..).mpr ⟨val ρ t,(sat_inst ..).mp (ih ρ h)⟩
  | exE _ _ ih jh =>
    obtain ⟨x,hx⟩ := (sat_ex ..).mp (ih ρ h)
    exact (sat_lift ..).mp (jh _ (((raise_iff x).mpr h).cons hx))
  | refl t => rfl
  | replace p _ _ ih jh =>
    have e := ih ρ h
    rw [sat] at e
    rw [sat_inst,← e,← sat_inst]
    exact jh ρ h

theorem sound {p : Form n} (d : Proof [] p) (ρ : Fin n → M) : sat ρ p :=
  soundCtx d ρ (by simp [SatCtx])
end LTF.A.Model
