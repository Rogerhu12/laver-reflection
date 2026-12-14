import LTF.L1.Back

/-! Invert an internally forced atom. Its premises must themselves be
provable in the same model. Comprehension only uses the forcing bound
from the hypothesis. It does not enumerate the possible clause instances. -/
namespace LTF.LD
open Laver.Arith
open LTF.A.Model
open LTF.B.Internal
open LTF.B.HeadCheck

variable {M : Type} [Ops M] {n : Nat}

def Holds (cs : List Clause) (x : M) : Prop :=
  sat (ext x Fin.elim0) (Horn.prov cs (.var 0))

theorem satHolds (ρ : Fin n → M) (cs : List Clause) (a : Term n) :
    sat ρ (Horn.prov cs a) ↔ Holds cs (val ρ a) := by
  let σ : Laver.Arith.Sub 1 n := fun _ => a
  have h := sat_sub ρ σ (Horn.prov cs (.var 0))
  have e : (fun i => val ρ (σ i)) = ext (val ρ a) Fin.elim0 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [Horn.sub_prov,e] at h
  exact h

theorem holdsDef (cs : List Clause) : Definable (Holds (M := M) cs) := by
  refine ⟨[],fun ρ _ => ⟨Horn.prov cs (.var 0),fun e => ?_⟩⟩
  exact satHolds (join ρ e) cs (.var 0)

private theorem allInputs (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : ∀ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) → sat η p) :
    sat ρ (B.Internal.bind false n k p) := by
  induction k with
  | zero => exact h ρ (fun _ => rfl)
  | succ k ih =>
    change sat ρ (B.Internal.bind false n k (.all p))
    apply ih
    intro η he
    rw [sat]
    intro x
    apply h
    intro t
    rw [upN,val_lift,he]

variable [IsPA M]

private theorem satClosure (ρ : Fin n → M) (s x : Term n) (cs : List Clause)
    (h : ∀ c ∈ cs, ∀ γ : Fin c.arity → M, val ρ x = val γ c.head →
      A.Model.bit (val ρ s) (val γ c.lhs) → A.Model.bit (val ρ s) (val γ c.rhs) →
      A.Model.bit (val ρ s) (val ρ x)) : sat ρ (Horn.rules s x cs) := by
  induction cs with
  | nil => change val ρ x = val ρ x; rfl
  | cons c cs ih =>
    rw [Horn.rules,sat_and]
    refine ⟨?_,ih (fun r hr => h r (.tail _ hr))⟩
    unfold Horn.clause
    apply allInputs
    intro η he
    rw [Horn.action,sat,sat,he,val_sub]
    intro hx
    rw [sat,satBit,he,val_sub]
    intro hl
    rw [sat,satBit,he,val_sub]
    intro hr
    rw [satBit,he,he]
    exact h c (.head _) _ hx hl hr

private theorem holdsFire {cs : List Clause} {c : Clause} (hc : c ∈ cs)
    (γ : Fin c.arity → M) (l : Holds cs (val γ c.lhs)) (r : Holds cs (val γ c.rhs)) :
    Holds cs (val γ c.head) := by
  have pf : Proof [Horn.prov cs (c.lhs.sub (ids c.arity)),
      Horn.prov cs (c.rhs.sub (ids c.arity))] (Horn.prov cs (c.head.sub (ids c.arity))) :=
    Horn.fire hc (ids c.arity) (.here _ _) ((Proof.here _ _).more _)
  rw [tId,tId,tId] at pf
  have h := sound (Proof.intro (Proof.intro pf)) γ
  change sat γ (Horn.prov cs c.rhs) → sat γ (Horn.prov cs c.lhs) →
    sat γ (Horn.prov cs c.head) at h
  rw [satHolds,satHolds,satHolds] at h
  exact h r l

theorem forceInvariant {cs : List Clause} {P : M → Prop} (hd : Definable P)
    (hz : P (num 0)) (hc : ∀ c ∈ cs, ∀ γ : Fin c.arity → M,
      P (val γ c.lhs) → P (val γ c.rhs) → P (val γ c.head))
    (ρ : Fin n → M) (a : Term n) (hp : sat ρ (Horn.prov cs a)) : P (val ρ a) := by
  rw [Horn.prov,sat_ex] at hp
  obtain ⟨b,hb⟩ := hp
  obtain ⟨s,put,get⟩ := table hd (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  refine get (val ρ a) (hs ?_)
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    exact put _ (zero_lt_succ b) hz
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satClosure
    intro c hmem γ e hl hr
    rw [val_lift] at hl hr ⊢
    apply put x (lt_succ.mpr lexb)
    change x = val γ c.head at e
    rw [e]
    exact hc c hmem γ (get _ hl) (get _ hr)

/-- Cutting the target atom out of the provable atoms gives a closed
bounded table unless the target has a last rule with provable premises. -/
theorem lastRule {cs : List Clause} {a : M} (hn : a ≠ num 0) (hp : Holds cs a) :
    ∃ c ∈ cs, ∃ γ : Fin c.arity → M,
      val γ c.head = a ∧ Holds cs (val γ c.lhs) ∧ Holds cs (val γ c.rhs) := by
  apply Classical.byContradiction
  intro no
  have hd : Definable (fun j : M => Holds cs j ∧ j ≠ a) :=
    dp_and (holdsDef cs) (dp_not (dp_eq (dt_var 0) (dt_const a)))
  have hz : Holds cs (num 0 : M) :=
    (satHolds (M := M) Fin.elim0 cs (.num 0)).mp (sound (Horn.zero cs) Fin.elim0)
  refine (forceInvariant (cs := cs) hd ⟨hz,Ne.symm hn⟩ ?_
    (ext a Fin.elim0) (.var 0) hp).2 rfl
  intro c hc γ hl hr
  exact ⟨holdsFire hc γ hl.1 hr.1,fun e => no ⟨c,hc,γ,e,hl.1,hr.1⟩⟩

end LTF.LD
