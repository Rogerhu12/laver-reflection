import LTF.I.Parallel
import LTF.B.HornPA

/-! Recover both premises inside a model by deleting the single target
atom from the definable set of forced atoms. -/
namespace LTF.I.Translate.PAInd
open Laver.Arith (Term Form Proof)
open A.Model B.Internal
variable {M : Type} [Ops M] {n : Nat}

def Derived (cs : List Clause) (x : M) : Prop :=
  sat (ext x Fin.elim0) (Horn.prov cs (.var 0))

theorem satDerived (ρ : Fin n → M) (cs : List Clause) (x : Term n) :
    sat ρ (Horn.prov cs x) ↔ Derived cs (val ρ x) := by
  have h := sat_sub ρ (fun _ : Fin 1 => x) (Horn.prov cs (.var 0))
  rw [Horn.sub_prov] at h
  have e : (fun _ : Fin 1 => val ρ x) = ext (val ρ x) Fin.elim0 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [e] at h
  exact h

theorem derivedDef (cs : List Clause) : Definable (Derived (M := M) cs) := by
  refine ⟨[],fun ρ _ => ⟨Horn.prov cs (.var (slot (0 : Fin 1))),?_⟩⟩
  intro e
  rw [satDerived,val,join_slot]

variable [IsPA M] {cs : List Clause}

theorem derivedStep (c : Clause) (hc : c ∈ cs) : Stable (Derived (M := M) cs) c := by
  intro ρ
  let σ : Laver.Arith.Sub c.arity c.arity := fun i => .var i
  let p := fun t : Term c.arity => Horn.prov cs (t.sub σ)
  have step : Proof [] (.imp (p c.lhs) (.imp (p c.rhs) (p c.head))) :=
    .intro (.intro (Horn.fire hc σ ((Proof.here _ _).more _) (.here _ _)))
  have h := sound step ρ
  simp only [p, sat, satDerived, val_sub, σ, val] at h
  exact h

theorem unpack {x : M} (hn : x ≠ num 0) (hx : Derived cs x) :
    ∃ c ∈ cs, ∃ γ : Fin c.arity → M, val γ c.head = x ∧
      Derived cs (val γ c.lhs) ∧ Derived cs (val γ c.rhs) := by
  apply Classical.byContradiction
  intro no
  let P := fun i : M => Derived cs i ∧ i ≠ x
  have hd : Definable P :=
    dp_and (derivedDef cs) (dp_not (dp_eq (dt_var 0) (dt_const x)))
  have hz : P (num 0) :=
    ⟨(satDerived (M := M) Fin.elim0 cs (.num 0)).mp (sound (Horn.zero cs) Fin.elim0),Ne.symm hn⟩
  have step : ∀ c ∈ cs, Stable P c := by
    intro c hc γ l r
    exact ⟨derivedStep c hc γ l.1 r.1,fun e => no ⟨c,hc,γ,e,l.1,r.1⟩⟩
  exact (horn hd hz step (ext x Fin.elim0) (.var 0) hx).2 rfl

end LTF.I.Translate.PAInd
