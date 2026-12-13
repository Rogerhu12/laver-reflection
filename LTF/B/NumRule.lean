import LTF.B.HornPA
import LTF.B.HornEval
import LTF.B.Circuit

namespace LTF.B.Internal
open Laver.Arith
variable {n m : Nat}

/-- The two syntax trees have to be generated together. Their tag is
distinct from the tag of every proof record. -/
def ticket (k a b : Term n) : Term n := nodeT 1 [k,a,b]

@[simp] theorem sub_ticket (σ : Sub n m) (k a b : Term n) :
    (ticket k a b).sub σ = ticket (k.sub σ) (a.sub σ) (b.sub σ) := rfl

@[simp] theorem eval_ticket (ρ : Env n) (k a b : Term n) :
    (ticket k a b).eval ρ = node 1 [k.eval ρ,a.eval ρ,b.eval ρ] := rfl

def auth (t : Theory) (x : Nat) : Prop :=
  x = 0 ∨ recordOk t x = true ∨ ∃ k : Nat, x = node 1 [k,(nm k 0).code,(nm k 1).code]

theorem auth_zero (t : Theory) : auth t 0 := Or.inl rfl

private theorem node_nonzero (tag : Nat) (xs : List Nat) : node tag xs ≠ 0 :=
  cons_ne_zero _ _

theorem auth_fields (t : Theory) (d w l q : Nat) :
    auth t (fields d w l q) ↔ recordOk t (fields d w l q) = true := by
  simp [auth, fields, node_nonzero, node_inj]

theorem auth_ticket (t : Theory) (k a b : Nat) :
    auth t (node 1 [k,a,b]) ↔ a = (nm k 0).code ∧ b = (nm k 1).code := by
  simp [auth, recordOk, node_nonzero, node_inj]

def seedNum : Clause :=
  ⟨0,.num 0,.num 0,ticket (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)⟩

def stepNum : Clause :=
  ⟨3,ticket (.var 0) (.var 1) (.var 2),.num 0,
    ticket (next (.var 0))
      (packT 1 (.var 2) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code))⟩

private theorem seedAuth (t : Theory) (a b : Nat) (ha : a = (nm 0 0).code)
    (hb : b = (nm 0 1).code) :
    Horn.Sound (auth t) ⟨0,.num 0,.num 0,ticket (.num 0) (.num a) (.num b)⟩ := by
  unfold Horn.Sound
  intro ρ _ _
  simp only [eval_ticket, Term.eval, auth_ticket]
  exact ⟨ha, hb⟩

theorem seedNum_sound (t : Theory) : Horn.Sound (auth t) seedNum :=
  seedAuth t _ _ rfl rfl

private theorem stepAuth (t : Theory) (r u : Nat)
    (hr : r = (succAt 1 0).code) (hu : u = (succAt 0 1).code) :
    Horn.Sound (auth t) ⟨3,ticket (.var 0) (.var 1) (.var 2),.num 0,
      ticket (next (.var 0)) (packT 1 (.var 2) (.num r)) (packT 0 (.var 1) (.num u))⟩ := by
  unfold Horn.Sound
  intro ρ h _
  simp only [eval_ticket, Term.eval, auth_ticket] at h
  simp only [eval_ticket, eval_packT, next, Term.eval, auth_ticket, h.1, h.2]
  rw [nm, nm, pack_code, pack_code, hr, hu]
  exact ⟨rfl,rfl⟩

theorem stepNum_sound (t : Theory) : Horn.Sound (auth t) stepNum :=
  stepAuth t _ _ rfl rfl

variable {cs : List Clause} {Γ : Context n}

theorem seedNum_rule (h : seedNum ∈ cs) :
    Proof Γ (Horn.prov cs
      (ticket (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code))) :=
  Horn.fire h (fun i => Fin.elim0 i) (Horn.zero cs) (Horn.zero cs)

theorem stepNum_rule (h : stepNum ∈ cs) (k a b : Term n)
    (p : Proof Γ (Horn.prov cs (ticket k a b))) :
    Proof Γ (Horn.prov cs (ticket (next k)
      (packT 1 b (.num (succAt 1 0).code))
      (packT 0 a (.num (succAt 0 1).code)))) :=
  Horn.fire h (extend k (extend a (extend b (fun i => Fin.elim0 i)))) p (Horn.zero cs)

end LTF.B.Internal
