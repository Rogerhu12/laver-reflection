import LTF.TOP3.ColumnRegister

/-! The compiler uses exactly one of the two registers in its
variable numeral expression. The other six slots and their codes
do not enter the freshness argument. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}
open LTF.B (Fm nm nm_free succAt succAt_free)
open LTF.B.Internal (expr)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.TOP3.Register (Has enclose)
variable {c : Chain T h H l X}

open LTF.B.Internal
section
variable {read : M → M → Prop}
variable (g : Command.Good c.series (edit p d) read v d)
  (hd : lt d H)
  (evidence : ByValue c.series p d v)
include g hd evidence

theorem numLeafBy (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z w : Nat)
    (fresh : z ≠ w) :
    Independent c.series p d v (num z) (val ρ (expr Circuit.regs (.num w))) := by
  change Independent c.series p d v (num z)
    (enclose (1-w) (val ρ (Circuit.prev (1-w))) (num (succAt (1-w) w).code))
  apply successorBy g hd evidence fresh
  intro n
  have t := readyBy g hd evidence z (ρ 0) (ρ 1) (ρ 2) known
  have e : 1-w = 0 ∨ 1-w = 1 := by omega
  rcases e with h|h
  · rw [h] at n ⊢
    exact t.1 (fun e => n (num_inj.mp e))
  · rw [h] at n ⊢
    exact t.2 (fun e => n (num_inj.mp e))

theorem templateBy (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z : Nat)
    (a : B.X) (fresh : a.occurs z = false) :
    Independent c.series p d v (num z) (val ρ (expr Circuit.regs a)) := by
  induction a with
  | lit a => exact literalBy g hd evidence (a := a) fresh
  | num w => exact numLeafBy g hd evidence ρ known z w (by simpa [B.X.occurs] using fresh)
  | neg a ih => exact indNegBy g hd (ih fresh)
  | imp a b i j =>
    simp only [B.X.occurs,Bool.or_eq_false_iff] at fresh
    exact indImpBy g hd (i fresh.1) (j fresh.2)
  | all w a ih =>
    change Independent c.series p d v (num z) (quant (num w) (val ρ (expr Circuit.regs a)))
    apply indBindBy g hd
    intro n
    have ne : z ≠ w := fun e => n (congrArg num e)
    simp only [B.X.occurs,bne_iff_ne.mpr ne,Bool.true_and] at fresh
    exact ih fresh

end

variable (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
  (hd : lt d H)
include g hd

theorem numLeaf (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z w : Nat)
    (fresh : z ≠ w) :
    Independent c.series p d v (num z) (val ρ (expr Circuit.regs (.num w))) :=
  numLeafBy g hd (byValue g) ρ known z w fresh

theorem template (ρ : Fin 9 → M) (known : Has (ρ 0) (ρ 1) (ρ 2)) (z : Nat)
    (a : B.X) (fresh : a.occurs z = false) :
    Independent c.series p d v (num z) (val ρ (expr Circuit.regs a)) :=
  templateBy g hd (byValue g) ρ known z a fresh

#print axioms template
end LTF.TOP3.Command.Env
