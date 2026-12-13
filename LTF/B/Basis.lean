import LTF.B.PR

/-!
Reduction of the convenient PR basis to a bare primitive recursion calculus.
The context X starts as a single number. Each primitive recursion adds two
projections, the counter and the previous value. The closure rules below
include no special purpose arithmetic, pairing, list, or proof operations.
-/
namespace LTF.B

abbrev RecEnv (X : Type) := X × Nat × Nat

def basicRec (b : Nat) (s : Nat → Nat → Nat) : Nat → Nat
  | 0 => b
  | i+1 => s i (basicRec b s i)

/-- A contextual presentation of the primitive recursive functions.
Weakening is composition with the projections discarding the two newest
variables. Only unary substitution is needed in this fragment. -/
inductive BasicPR : {X : Type} → (X → Nat) → Prop where
  | zero {X : Type} : BasicPR (fun _ : X => 0)
  | succ {X : Type} {f : X → Nat} (hf : BasicPR f) : BasicPR (fun x => f x + 1)
  | id : BasicPR (fun x : Nat => x)
  | index {X : Type} : BasicPR (fun t : RecEnv X => t.2.1)
  | prev {X : Type} : BasicPR (fun t : RecEnv X => t.2.2)
  | weaken {X : Type} {f : X → Nat} (hf : BasicPR f) :
      BasicPR (fun t : RecEnv X => f t.1)
  | comp {X : Type} {f : Nat → Nat} {g : X → Nat} (hf : BasicPR f) (hg : BasicPR g) :
      BasicPR (fun x => f (g x))
  | prec {X : Type} {b n : X → Nat} {s : RecEnv X → Nat}
      (hb : BasicPR b) (hs : BasicPR s) (hn : BasicPR n) :
      BasicPR (fun x => basicRec (b x) (fun i r => s (x,i,r)) (n x))

namespace BasicPR

variable {X : Type} {f g n : X → Nat}

theorem congr (hf : BasicPR f) (h : ∀ x, f x = g x) : BasicPR g :=
  funext h ▸ hf

theorem const (c : Nat) : BasicPR (fun _ : X => c) := by
  induction c with
  | zero => exact zero
  | succ _ ih => exact ih.succ

theorem ifz (hn : BasicPR n) (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => if n x = 0 then f x else g x) := by
  apply (hf.prec hg.weaken hn).congr
  intro x
  cases n x <;> simp [basicRec]

theorem add (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => f x + g x) := by
  apply (hf.prec prev.succ hg).congr
  intro x
  induction g x with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem mul (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => f x * g x) := by
  apply (zero.prec (prev.add hf.weaken) hg).congr
  intro x
  induction g x with
  | zero => rfl
  | succ _ ih => rw [basicRec, ih, Nat.mul_succ]

theorem pow (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => f x ^ g x) := by
  apply ((const 1).prec (prev.mul hf.weaken) hg).congr
  intro x
  induction g x with
  | zero => rfl
  | succ _ ih => rw [basicRec, ih, Nat.pow_succ]

theorem pred (hf : BasicPR f) : BasicPR (fun x => (f x).pred) := by
  apply (zero.prec index hf).congr
  intro x
  cases f x <;> rfl

theorem sub (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => f x - g x) := by
  apply (hf.prec prev.pred hg).congr
  intro x
  induction g x with
  | zero => rfl
  | succ _ ih =>
    rw [basicRec, ih]
    simp only [Nat.pred_eq_sub_one, Nat.sub_sub]

theorem pair (hf : BasicPR f) (hg : BasicPR g) :
    BasicPR (fun x => cons (f x) (g x)) :=
  ((const 2).pow hf).mul (((const 2).mul hg).succ)

theorem iterFrom {u : Nat → Nat} (hu : BasicPR u) (hf : BasicPR f) (hn : BasicPR n) :
    BasicPR (fun x => iterN u (f x) (n x)) := by
  apply (hf.prec (hu.comp prev) hn).congr
  intro x
  induction n x with
  | zero => rfl
  | succ _ ih => exact congrArg u ih

theorem parity : BasicPR (fun x : Nat => x % 2) := by
  apply (zero.prec (prev.ifz (const 1) zero) id).congr
  intro x
  induction x with
  | zero => rfl
  | succ n ih =>
    rw [basicRec, ih]
    dsimp only
    split <;> omega

theorem half : BasicPR (fun x : Nat => x / 2) := by
  apply (zero.prec ((parity.comp index).ifz prev prev.succ) id).congr
  intro x
  induction x with
  | zero => rfl
  | succ n ih =>
    rw [basicRec, ih]
    dsimp only
    split <;> omega

private theorem halves (a b i : Nat) (hi : i ≤ a) :
    iterN (fun x => x / 2) (cons a b) i = cons (a-i) b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterN, ih (by omega)]
    have h : a - i = (a - (i+1)) + 1 := by omega
    rw [h, cons_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem even_cons (a b : Nat) : cons a b % 2 = 0 ↔ 0 < a := by
  cases a with
  | zero => simp [cons]
  | succ a => simp [cons_succ]

/-- Increment the tentative valuation exactly while the current quotient is even.
For input zero the recursion has zero steps. -/
private def valuation (n : Nat) : Nat → Nat :=
  basicRec 0 (fun _ r => if iterN (fun x => x / 2) n r % 2 = 0 then r+1 else r)

private theorem valuation_cons (a b i : Nat) :
    valuation (cons a b) i = min a i := by
  induction i with
  | zero => simp [valuation, basicRec]
  | succ i ih =>
    unfold valuation at *
    rw [basicRec, ih, halves a b _ (Nat.min_le_left _ _)]
    simp only [even_cons]
    split <;> omega

theorem fst : BasicPR hd := by
  apply (zero.prec ((parity.comp (half.iterFrom id.weaken prev)).ifz prev.succ prev) id).congr
  intro n
  change valuation n n = hd n
  by_cases hn : n = 0
  · subst n
    rw [hd_zero]
    rfl
  rw [← cons_hd_tl hn, valuation_cons, Nat.min_eq_left (Nat.le_of_lt (left_lt_cons _ _)),
    hd_cons]

theorem snd : BasicPR tl := by
  apply (half.comp (half.iterFrom id fst)).congr
  intro n
  by_cases hn : n = 0
  · simp [hn, iterN]
  rw [← cons_hd_tl hn, hd_cons, tl_cons, halves _ _ _ (Nat.le_refl _), Nat.sub_self]
  simp only [cons, Nat.pow_zero, Nat.one_mul]
  omega

end BasicPR

/-- Every program certified by PR uses only ordinary primitive recursion. -/
theorem PR.standard {f : Nat → Nat} (h : PR f) : BasicPR f := by
  induction h with
  | id => exact .id
  | const c => exact .const c
  | succ _ ih => exact ih.succ
  | comp _ _ h j => exact h.comp j
  | pair _ _ h j => exact h.pair j
  | fst => exact .fst
  | snd => exact .snd
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact h.mul j
  | sub _ _ h j => exact h.sub j
  | ifz _ _ _ h j k => exact h.ifz j k
  | iter _ b h => exact h.iterFrom (.const b) .id
  | iterFrom _ _ _ h j k => exact h.iterFrom j k

end LTF.B
