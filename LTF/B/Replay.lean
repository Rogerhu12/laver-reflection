import LTF.B.Rules
import LTF.B.NumRule

namespace LTF.B.Internal.Replay
open Laver.Arith
open Circuit (regs)
open X

variable {n : Nat} {cs : List Clause} {Γ : Context n}

/-- The three varying inputs to a logical axiom pattern are the index
and the two numeral graphs. The remaining registers cannot be read by
a leaf instruction. -/
def numbers : Term 9 := ticket (.var 0) (.var 1) (.var 2)

def read (p : Plan) (a : X) : Term 9 := verified (emit regs p) (expr regs a)

def leaf (p : Plan) (a : X) : Clause := ⟨9, numbers, .num 0, read p a⟩

/-- Compile *only* the leaf patterns and ordinary inference rules. None
of the transitions on the generator registers is a clause. -/
def library : Plan → X → List Clause
  | .old _, _ => []
  | .gen x a p, _ => «generalize» x :: library p a
  | .mp a b p q, _ => modus :: (library p (imp a b) ++ library q a)
  | p, a => [leaf p a]

theorem num_codes (ρ : Env 9) (t : Theory) (h : auth t (numbers.eval ρ)) :
    Registers.Codes ρ regs false (ρ 0 + 1) ⟨[],[]⟩ := by
  have e := (auth_ticket t (ρ 0) (ρ 1) (ρ 2)).mp h
  refine ⟨fun v => ?_, by simp⟩
  change (Circuit.num v).eval ρ = _
  have g (x : Nat) (j : x ≤ 1) : (Circuit.prev x).eval ρ = (nm (ρ 0) x).code := by
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl|rfl
    · exact e.1
    · exact e.2
  rw [Circuit.num, eval_packT, g _ (by omega), nm, pack_code]
  rfl

theorem auth_of_codes {p : Tape} {a : Fm} {r : RecT n} {b : Term n} {ρ : Env n}
    {t : Theory} (hr : r.Codes ρ p a) (hb : b.eval ρ = a.code)
    (hc : check t p a = true) : auth t ((verified r b).eval ρ) := by
  rw [eval_verified, auth_fields, hr.1, hr.2.1, hr.2.2.1, hb]
  exact (recordOk_record t p a).trans hc

theorem leaf_sound (e : Unary) {p : Plan} {a : X} (h : Typed false p a) :
    Horn.Sound (auth (.te e)) (leaf p a) := by
  intro ρ ht _
  have he := num_codes ρ (.te e) ht
  exact auth_of_codes (emit_codes h he) (expr_eval he a)
    (lift_check e (h.correct _ _ (by simp)))

def Valid (e : Unary) (l : List Clause) := ∀ c ∈ l, Horn.Sound (auth (.te e)) c

theorem library_sound (e : Unary) {p : Plan} {a : X} {u : Bool} (h : Typed u p a) :
    Valid e (library p a) := by
  induction h with
  | old => simp [Valid,library]
  | mp _ _ i j =>
    intro c hc
    rw [library,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modus_sound (auth_fields (.te e))
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library,List.mem_cons] at hc
    rcases hc with rfl|h
    · exact generalize_sound (auth_fields (.te e)) x
    · exact i _ h
  | const h f => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.const h f)
  | selfInst v a => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.selfInst v a)
  | k a b => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.k a b)
  | s a b c => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.s a b c)
  | c a b => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.c a b)
  | dist x a b h => simpa only [Valid, library, List.forall_mem_singleton] using leaf_sound e (.dist x a b h)

def prior (v : Nat) := read (.old v) (imp (num v) (natAt v))

theorem replay {u : Bool} {p : Plan} {a : X} (h : Typed u p a)
    (v : Vec 9 n) (numOK : Proof Γ (Horn.prov cs (numbers.sub v)))
    (oldOK : ∀ j, j ≤ 1 → Proof Γ (Horn.prov cs ((prior j).sub v)))
    (inc : ∀ c ∈ library p a, c ∈ cs) :
    Proof Γ (Horn.prov cs ((read p a).sub v)) := by

  induction h with
  | old i h _ => exact oldOK i h
  | @mp a b p q hp hq i j =>
    rw [library] at inc
    have f := i (fun c hc => inc c (.tail _ (List.mem_append_left _ hc)))
    have g := j (fun c hc => inc c (.tail _ (List.mem_append_right _ hc)))
    simp only [read,emit,expr,sub_verified,sub_mpT,sub_nodeT,List.map_cons,List.map_nil] at f g ⊢
    exact mp_rule (inc _ (.head _)) _ _ _ _ f g
  | @gen x a p _ i =>
    rw [library] at inc
    have f := i (fun c hc => inc c (.tail _ hc))
    simp only [read,emit,expr,sub_verified,sub_genT,sub_nodeT,List.map_cons,List.map_nil,Term.sub] at f ⊢
    exact gen_rule (inc _ (.head _)) _ _ f
  | _ =>
    simp only [library] at inc
    exact Horn.fire (inc _ (.head _)) v numOK (Horn.zero _)

end LTF.B.Internal.Replay
