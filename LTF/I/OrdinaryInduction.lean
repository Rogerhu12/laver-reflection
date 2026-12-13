import LTF.B.HeadModel
import LTF.I.Translate

/-! A definable invariant of every forced Horn atom in an arbitrary PA
model. Only the head is bounded in the rule. The global elimination
half of finite comprehension is essential for reading both premises. -/
namespace LTF.I.Translate.PAInd
open Laver.Arith (Term Form Proof Context)
open A.Model B.Internal B.HeadCheck
variable {M : Type} [Ops M] {n : Nat}

def Stable (P : M → Prop) (c : Clause) : Prop :=
  ∀ γ : Fin c.arity → M, P (val γ c.lhs) → P (val γ c.rhs) → P (val γ c.head)

private theorem bindAll (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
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

private theorem satRules (ρ : Fin n → M) (s x : Term n) (cs : List Clause)
    (h : ∀ c ∈ cs, ∀ γ : Fin c.arity → M, val ρ x = val γ c.head →
      A.Model.bit (val ρ s) (val γ c.lhs) → A.Model.bit (val ρ s) (val γ c.rhs) →
      A.Model.bit (val ρ s) (val ρ x)) : sat ρ (Horn.rules s x cs) := by
  induction cs with
  | nil => change val ρ x = val ρ x; rfl
  | cons c cs ih =>
    rw [Horn.rules,sat_and]
    refine ⟨?_,ih (fun r hr => h r (.tail _ hr))⟩
    unfold Horn.clause
    apply bindAll
    intro η he
    rw [Horn.action,sat,sat,he,val_sub]
    intro hx hl hr
    rw [satBit,he,val_sub] at hl hr
    rw [satBit,he,he]
    exact h c (.head _) _ hx hl hr

theorem horn {P : M → Prop} (hd : Definable P) (h₀ : P (num 0))
    {cs : List Clause} (step : ∀ c ∈ cs, Stable P c)
    (ρ : Fin n → M) (a : Term n) (hp : sat ρ (Horn.prov cs a)) : P (val ρ a) := by
  rw [Horn.prov,sat_ex] at hp
  obtain ⟨b,hb⟩ := hp
  obtain ⟨s,put,get⟩ := B.HeadCheck.table hd (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  apply get _
  apply hs
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    exact put _ (zero_lt_succ b) h₀
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satRules
    intro c hc γ e hl hr
    rw [val_lift] at hl hr ⊢
    apply put x (lt_succ.mpr lexb)
    have hh := step c hc γ (get _ hl) (get _ hr)
    rw [← e] at hh
    exact hh

def result (r q : M) : M := pair (num 6) (pair r (pair q (num 0)))

theorem ordinary {P : M → Prop} (hd : Definable P) (h₀ : P (num 0))
    (step : ∀ c ∈ program, Stable P c) {r q : M}
    (h : sat (ext r (ext q Fin.elim0)) Translate.ordinary) : P (result r q) :=
  horn hd h₀ step (ext r (ext q Fin.elim0)) (nodeT 6 [.var 0,.var 1]) h

omit [IsPA M] in
theorem definableAt (ρ : Fin n → M) (p : Form (n+1)) :
    Definable (fun x => sat (ext x ρ) p) := by
  classical
  refine ⟨List.ofFn ρ, ?_⟩
  intro k η cov
  have hit (i : Fin n) : ∃ j, η j = ρ i :=
    cov _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let σ : Laver.Arith.Sub (n+1) (k+1) :=
    Fin.cases (.var 0) (fun i => .var (param 1 (Classical.choose (hit i))))
  refine ⟨p.sub σ, ?_⟩
  intro e
  rw [sat_sub]
  have he : (fun i => val (join η e) (σ i)) = ext (e 0) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (join_param η e (Classical.choose (hit j))).trans
        (Classical.choose_spec (hit j))
  rw [he]

theorem sequent {Γ : Context n} (p : Form (n+1)) (r q : Term n)
    (base : Proof Γ (p.inst (.num 0)))
    (rules : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin n → N), SatCtx ρ Γ →
      ∀ c ∈ program, Stable (fun x => sat (ext x ρ) p) c) :
    Proof Γ (.imp (A.Outer.bin Translate.ordinary r q) (p.inst (nodeT 6 [r,q]))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  rw [sat,I.Lines.binary,sat_inst]
  intro h
  exact ordinary (definableAt ρ p) ((sat_inst ..).mp (soundCtx base ρ ctx))
    (rules N ρ ctx) h

end LTF.I.Translate.PAInd
