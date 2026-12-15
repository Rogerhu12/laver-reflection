import LTF.TOP3.MatrixLiteral

/-! The registers are constrained by the checked ticket.
The induction includes the two internal numeral inputs and
the literal and binder cases of the register expression. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {z r : M}

open LTF.B (Fm nm nm_free succAt succAt_free)
open LTF.B.Internal (expr)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.TOP3.Register (Has enclose)

open LTF.I.References (proved_def)
open LTF.B.Internal.Replay (fixedRules)

def Ready (L : Series T h H l) (p : Env.Finite P b) (d K R B v x k : M) :=
  ∀ a u, Has k a u → (x ≠ num 0 → Independent L p d K R B v x a) ∧
    (x ≠ num 1 → Independent L p d K R B v x u)

theorem readyDef (C : Chain T h H l X) (p : Env.Finite P b) (d K R B v x : M) :
    Definable (Ready C.series p d K R B v x) := by
  unfold Definable Ready Has Independent LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₂ (correspondsDef C (Env.liftFinite p d) K R B v (Env.offDef d b x))
    | apply app₁ (proved_def fixedRules)
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_and
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

variable (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
  (hi : le (add R (S (S (Syntax.peak d)))) H)
include g hi


theorem readyBy (z : Nat) (k : M) : Ready C.series p d K R B v (num z) k := by
  apply strong_induction_on k (readyDef C p d K R B v (num z))
  intro r prior a u checked
  cases Register.previous checked with
  | seed =>
    exact ⟨fun n => literalBy (C := C) g hi (nm_free 0 0 z (fun e => n (congrArg num e))),
      fun n => literalBy (C := C) g hi (nm_free 0 1 z (fun e => n (congrArg num e)))⟩
  | step k a b prev =>
    have ok := prior _ (lt_succ_self k) a b prev
    exact ⟨fun n => successorBy (C := C) g hi (i := 1) (j := 0) (z := z)
        (fun e => n (congrArg num e)) (fun h => ok.2 (fun e => h (num_inj.mp e))),
      fun n => successorBy (C := C) g hi (i := 0) (j := 1) (z := z)
        (fun e => n (congrArg num e)) (fun h => ok.1 (fun e => h (num_inj.mp e)))⟩

open LTF.B.Internal

theorem numLeafBy (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z w : Nat)
    (fresh : z ≠ w) :
    Independent C.series p d K R B v (num z) (val ρ (expr Circuit.regs (.num w))) := by
  change Independent C.series p d K R B v (num z)
    (enclose (1-w) (val ρ (Circuit.prev (1-w))) (num (succAt (1-w) w).code))
  apply successorBy (C := C) g hi fresh
  intro n
  have t := readyBy (C := C) g hi z (ρ 0) (ρ 1) (ρ 2) known
  have e : 1-w = 0 ∨ 1-w = 1 := by omega
  rcases e with h|h
  · rw [h] at n ⊢
    exact t.1 (fun e => n (num_inj.mp e))
  · rw [h] at n ⊢
    exact t.2 (fun e => n (num_inj.mp e))

theorem templateBy (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z : Nat)
    (a : LTF.B.X) (fresh : a.occurs z = false) :
    Independent C.series p d K R B v (num z) (val ρ (expr Circuit.regs a)) := by
  induction a with
  | lit a => exact literalBy (C := C) g hi (a := a) fresh
  | num w => exact numLeafBy (C := C) g hi ρ known z w (by simpa [LTF.B.X.occurs] using fresh)
  | neg a ih => exact indNegBy (C := C) g (ih fresh)
  | imp a b i j =>
    simp only [LTF.B.X.occurs,Bool.or_eq_false_iff] at fresh
    exact indImpBy (C := C) g hi (i fresh.1) (j fresh.2)
  | all w a ih =>
    change Independent C.series p d K R B v (num z) (quant (num w) (val ρ (expr Circuit.regs a)))
    apply indBindBy (C := C) g hi
    intro n
    have ne : z ≠ w := fun e => n (congrArg num e)
    simp only [LTF.B.X.occurs,bne_iff_ne.mpr ne,Bool.true_and] at fresh
    exact ih fresh

#print axioms templateBy
end LTF.TOP3.Command.Age.Matrix
