import LTF.TOP3.Check
import LTF.TOP3.History

/-!
# Induction along the actual numeral history

The induction formula asks about the digit read from the original T04 list.
It does not quantify over arbitrary cuts of an arithmetic or set-theoretic
initial segment.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.B.ArithGraph (Entry InOmega)

namespace Reading
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} (R : Reading a ρ r) {h m : M} {K l e : α}

theorem inductHistory (t : R.History h m K) {P : α → Prop}
    (d : ∃ p : M → Prop, Definable p ∧ ∀ {b x}, R.link b x → (p b ↔ P x))
    (zero : ∀ z, (∀ x, ¬ r x z) → P z)
    (next : ∀ i j, P i → B.IsSucc r i j → P j) : P K := by
  obtain ⟨p,dp,read⟩ := d
  let A := fun i => le i m → ∀ b, Gets h i b → p b
  have da : Definable A := by
    have dh := gets_def h
    unfold A le
    definable
  have start : A (num 0) := by
    intro _ b hb
    obtain ⟨z,⟨c,hc,k⟩,hz⟩ := t.first
    rw [gets_unique hb hc]
    exact (read k).mpr (zero z hz)
  have step : ∀ i, A i → A (S i) := by
    intro i ih small b hb
    have low := lt_of_lt_of_le (lt_succ_self i) small
    obtain ⟨x,y,⟨c,hc,k⟩,⟨w,hw,v⟩,s⟩ := t.next i low
    have before := (read k).mp (ih (le_of_lt low) c hc)
    rw [gets_unique hb hw]
    exact (read v).mpr (next x y before s)
  obtain ⟨b,hb,bk⟩ := t.last
  exact (read bk).mp (induction_on m da start step (le_refl m) b hb)

theorem inOmega (t : R.History h m K) : InOmega r K := by
  apply (Critical.natural K).mpr
  intro s empty step
  refine R.inductHistory t (P := fun y => r y s) ?_ empty
    (fun i j hi hij => step i hi j hij)
  obtain ⟨b,bs⟩ := R.onto s
  obtain ⟨p,d,c⟩ := detectOfShown (R := R) (P := r)
    (Shown.member (Name.slot R 0) (Name.slot R 1))
  exact ⟨fun w => p w b,app₂ d (dt_var 0) (dt_const b),fun k => c k bs⟩

open Critical

theorem ofHistory (t : R.History h m K) (put : Adjoin r)
    {u : α} {band : α → α → Prop} (d : R.Detect band)
    (first : First r l e u) (start : ∀ z, (∀ x, ¬ r x z) → band z u)
    (advance : Advance r K l e band) : Sem r K l e := by
  have ok : Good r K l e u band K :=
    R.inductHistory t (goodDef d K l e u)
      (fun z empty => base put first.1 empty (start z empty))
      (fun _ _ good succ => promote put advance good succ)
  obtain ⟨D,g,z,w⟩ := finish put first ok
  exact ⟨D,g,z,u,w⟩

/-- The zero and the successors only need to preserve the invariant on the
existing action, without a separation row on an omega object. -/
def Action (K l e : α) : Prop :=
  Adjoin r ∧ ∃ (u : α) (band : α → α → Prop), R.Detect band ∧
    First r l e u ∧ (∀ z, (∀ x, ¬ r x z) → band z u) ∧ Advance r K l e band

theorem ofAction (t : R.History h m K) (A : R.Action K l e) : Sem r K l e := by
  obtain ⟨put,u,band,d,first,zero,advance⟩ := A
  exact R.ofHistory t put d first zero advance

end Reading

namespace Critical
variable {a : I.Levels} {Γ : Context 14}

def LocalAction (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r)
      (θ : Nat → α), (∀ i, R.link (σ (Reading.index 6 i)) (θ i)) ∧
      R.Action (θ 0) (θ 1) (θ 5)

theorem fromName (input : LocalAction a Γ) (name : Proof Γ (Top.name a)) :
    Top.RunProof a Γ := by
  apply components
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨α,r,R,θ,names,h⟩ := input M σ ctx
  obtain ⟨list,history⟩ := R.ofName σ rfl (names 0) (soundCtx name σ ctx)
  exact R.runAt σ θ rfl names (R.ofAction history h)

#print axioms Reading.inductHistory
#print axioms fromName
end Critical
end LTF.TOP3
