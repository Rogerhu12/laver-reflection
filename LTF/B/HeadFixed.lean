import LTF.B.HeadModel

/-! Inspect the head of each clause of the actual fixed catalogue. A numeral
ticket is distinguished by its outer tag. A typed constant is nonempty.
The old-register instruction contributes no clauses to a plan library. -/

namespace LTF.B.HeadCheck
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal

variable {M : Type} [Ops M] {n : Nat}
open LTF.B.Internal.Replay
variable [IsPA M]

private def Shape (x : M) : Prop :=
  ∀ d w l q : M, x = recCode d w l q → Head d

private def Gives (K : Type) [Ops K] (c : Clause) : Prop :=
  ∀ ρ : Fin c.arity → K, Shape (val ρ c.head)

private theorem verifiedShape (ρ : Fin n → M) (p : RecT n) (a : Term n)
    (ht : Head (val ρ p.tape)) : Shape (val ρ (verified p a)) := by
  intro d w l q h
  change recCode (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a) = recCode d w l q at h
  have e : val ρ p.tape = d := (pair_inj (pair_inj h).2).1
  exact e ▸ ht

private theorem checkedTape {p : Tape} {a : Fm} (h : check .zf p a = true) :
    Head (num (tapeCode p) : M) := by
  cases p with
  | nil => contradiction
  | cons l p => exact numeralHead l p

private theorem startGives (v : Nat) (hv : v ≤ 1) : Gives M (startClause v) := by
  intro ρ
  change Fin 0 → M at ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := expr Circuit.regs (X.imp (X.num v) (X.natAt v))
  change Shape (val ρ ((verified (Circuit.old v) a).sub σ))
  rw [sub_verified]
  refine verifiedShape ρ ((Circuit.old v).sub σ) (a.sub σ) ?_
  have ht := checkedTape (M := M) (inv_all 1 v hv)
  have casesV : v = 0 ∨ v = 1 := by omega
  rcases casesV with rfl|rfl <;> exact ht

omit [IsPA M] in
theorem mpTape (ρ : Fin n → M) (p u : RecT n) (a b : Term n) :
    Head (val ρ (mpT p u a b).tape) :=
  Head.mp (val ρ b) (add (val ρ u.tape) (mul (val ρ u.span) (val ρ p.tape)))
    (val ρ u.len) (num 0) (val ρ a)

private theorem modusGives : Gives M modus := by
  intro ρ
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, nodeT 3 [.var 6, .var 7]⟩
  let u : RecT 8 := ⟨.var 3, .var 4, .var 5, .var 6⟩
  exact verifiedShape ρ (mpT p u (.var 6) (.var 7)) (.var 7)
    (mpTape ρ p u (.var 6) (.var 7))

private theorem genGives (x : Nat) : Gives M («generalize» x) := by
  intro ρ
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let a : Term 4 := nodeT 4 [.num x, .var 3]
  exact verifiedShape ρ (genT x (.var 3) p) a
    (Head.gen (val ρ a) (ρ 0) (num 0) (num x) (ρ 3))

private theorem leafGives (p : Plan) (a : X)
    (ht : ∀ ρ : Fin 9 → M, Head (val ρ (emit Circuit.regs p).tape)) :
    Gives M (leaf p a) :=
  fun ρ => verifiedShape ρ (emit Circuit.regs p) (expr Circuit.regs a) (ht ρ)

private theorem logicTape (ρ : Fin n → M) (k : Nat) (hk : k < 7)
    (xs : List (Term n)) (a : Term n) :
    Head (val ρ (singleT (nodeT k xs) a).tape) :=
  Head.logic (val ρ a) (num 0) (num k) (val ρ (listT xs)) (small hk)

private theorem libraryGives {u : Bool} {p : Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, Gives M c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modusGives
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library, List.mem_cons] at hc
    rcases hc with rfl|h
    · exact genGives x
    · exact i _ h
  | const h _ =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact checkedTape h
  | _ =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    rw [emit]
    refine logicTape ρ _ ?_ _ _
    decide

private theorem ticketShape (ρ : Fin n → M) (i a b : Term n) :
    Shape (val ρ (ticket i a b)) := by
  intro d w l q h
  change pair (num 1) (val ρ (listT [i,a,b])) = recCode d w l q at h
  exact (oneNe (pair_inj h).1).elim

private theorem directGives (e : Unary) : Gives M (direct e) := by
  intro ρ
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  exact verifiedShape ρ (singleT (nodeT 8 [.var 0]) a) a
    (Head.scheme (val ρ a) (num 0) (ρ 0))

private theorem extraGives (e : Unary) : Gives M (extra e) := by
  intro ρ
  change Fin 9 → M at ρ
  let a := expr Circuit.regs (X.two e)
  exact verifiedShape ρ (Circuit.schemeT e) a
    (Head.scheme (val ρ a) (num 0) (add (add (ρ 0) (num 1)) (num 2)))

private theorem fixedGives (c : Clause) (hc : c ∈ fixedRules) : Gives M c := by
  simp only [fixedRules, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact directGives _
  · intro ρ
    exact ticketShape ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
  · intro ρ
    change Fin 3 → M at ρ
    exact ticketShape ρ (Laver.Arith.next (.var 0))
      (packT 1 (.var 2) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code))
  · exact startGives 0 (by decide)
  · exact startGives 1 (by decide)
  · exact extraGives _
  · exact modusGives
  · exact libraryGives (stepBlock 0 (by decide)).typed _ h
  · exact libraryGives (stepBlock 1 (by decide)).typed _ h
  · exact libraryGives (condBlock embedding sigmaHat).typed _ h

theorem fixedHeads (c : Clause) (hc : c ∈ fixedRules) (ρ : Fin c.arity → M)
    (d w l q : M) (h : val ρ c.head = recCode d w l q) : Head d :=
  fixedGives (M := M) c hc ρ d w l q h

end LTF.B.HeadCheck
