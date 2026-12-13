import LTF.LD.Last

/-! Separate the two scheme clauses from the rest of the fixed
catalogue, including constant ZF tapes in each compiled library. -/
namespace LTF.LD
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B
open LTF.B.Internal
open LTF.B.Internal.Replay

variable {M : Type} [Ops M] {n : Nat}

def Avoid (d : M) : Prop := ∀ q m l, d ≠ row q (one 0 (one 8 m)) l

def SafeHead (K : Type) [Ops K] (c : Clause) : Prop :=
  ∀ (γ : Fin c.arity → K) (d w l a : K), val γ c.head = recCode d w l a → Avoid d

variable [IsPA M]

private theorem diff {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b :=
  sound (A.Outer.neNum h) (M := M) Fin.elim0

private theorem readRule {q r p u s v : M} (e : row q r p = row u s v) : r = s :=
  (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1

private theorem ruleTag {q p i a : M} (h : i ≠ num 0) :
    Avoid (row q (pair i a) p) := by
  intro u m l e
  exact h (pair_inj (readRule e)).1

private theorem axTag {q p i a : M} (h : i ≠ num 8) :
    Avoid (row q (one 0 (pair i a)) p) := by
  intro u m l e
  have t := (pair_inj (pair_inj (readRule e)).2).1
  exact h (pair_inj t).1

private theorem constantTape {p : Tape} {a : Fm} (h : check .zf p a = true) :
    Avoid (num (tapeCode p) : M) := by
  cases p with
  | nil => contradiction
  | cons l p =>
    rcases l with ⟨u,r⟩
    have hr := (Bool.and_eq_true_iff.mp (check_iff.mp h).1).2
    rw [tapeCode_cons,numCons]
    change Avoid (pair (num (B.node 0 [u.code,r.code])) (num (tapeCode p)) : M)
    simp only [B.node,encList,id_eq,numCons]
    change Avoid (row (num u.code) (num r.code) (num (tapeCode p)) : M)
    cases r with
    | ax o =>
      cases o with
      | scheme m => simp [Line.ok, Origin.read] at hr
      | _ =>
        simp only [Rule.code,Origin.code,B.node,encList,id_eq,numCons]
        apply axTag
        exact diff (by decide)
    | _ =>
      simp only [Rule.code,B.node,encList,id_eq,numCons]
      apply ruleTag
      exact diff (by decide)

private theorem safeVerified (γ : Fin n → M) (p : RecT n) (a : Term n)
    (h : Avoid (val γ p.tape)) (d w l q : M) (e : val γ (verified p a) = recCode d w l q) :
    Avoid d := by
  change recCode (val γ p.tape) (val γ p.span) (val γ p.len) (val γ a) = recCode d w l q at e
  have ed : val γ p.tape = d := (pair_inj (pair_inj e).2).1
  exact ed ▸ h

theorem startSafe (v : Nat) (hv : v ≤ 1) : SafeHead M (startClause v) := by
  intro γ
  change Fin 0 → M at γ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := expr Circuit.regs (X.imp (X.num v) (X.natAt v))
  change ∀ d w l q, val γ ((verified (Circuit.old v) a).sub σ) = recCode d w l q → Avoid d
  rw [sub_verified]
  refine safeVerified γ ((Circuit.old v).sub σ) (a.sub σ) ?_
  have ht := constantTape (M := M) (inv_all 1 v hv)
  have casesV : v = 0 ∨ v = 1 := by omega
  rcases casesV with rfl|rfl <;> exact ht

theorem modusSafe : SafeHead M modus := by
  intro γ
  change Fin 8 → M at γ
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, nodeT 3 [.var 6, .var 7]⟩
  let u : RecT 8 := ⟨.var 3, .var 4, .var 5, .var 6⟩
  refine safeVerified γ (mpT p u (.var 6) (.var 7)) (.var 7) ?_
  change Avoid (row (γ 7) (three 1 (γ 5) (num 0) (γ 6)) (add (γ 3) (mul (γ 4) (γ 0))))
  exact ruleTag oneNe

private theorem genSafe (x : Nat) : SafeHead M («generalize» x) := by
  intro γ
  change Fin 4 → M at γ
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let a : Term 4 := nodeT 4 [.num x, .var 3]
  refine safeVerified γ (genT x (.var 3) p) a ?_
  change Avoid (row (val γ a) (three 2 (num 0) (num x) (γ 3)) (γ 0))
  apply ruleTag
  exact diff (by decide)

private theorem leafSafe (p : Plan) (a : X)
    (ht : ∀ γ : Fin 9 → M, Avoid (val γ (emit Circuit.regs p).tape)) :
    SafeHead M (leaf p a) :=
  fun γ => safeVerified γ (emit Circuit.regs p) (expr Circuit.regs a) (ht γ)

private theorem logicSafe (γ : Fin n → M) (k : Nat) (hk : k ≠ 8)
    (xs : List (Term n)) (a : Term n) :
    Avoid (val γ (singleT (nodeT k xs) a).tape) :=
  axTag (q := val γ a) (p := num 0) (a := val γ (listT xs)) (diff hk)

theorem librarySafe {u : Bool} {p : Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, SafeHead M c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modusSafe
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library, List.mem_cons] at hc
    rcases hc with rfl|h
    · exact genSafe x
    · exact i _ h
  | const h _ =>
    simp only [library, List.forall_mem_singleton]
    apply leafSafe
    intro γ
    exact constantTape h
  | _ =>
    simp only [library, List.forall_mem_singleton]
    apply leafSafe
    intro γ
    rw [emit]
    refine logicSafe γ _ ?_ _ _
    decide

end LTF.LD
