import LTF.TOP3.ColumnLiteral

/-! Induct on the internal numeral counter while carrying both
registers simultaneously. The induction hypothesis only ranges
over register pairs certified by the original fixed rules. -/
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

open LTF.I.References (proved_def)
open LTF.B.Internal.Replay (fixedRules)

def Ready (L : Series T h H l) (p : Finite P b) (d v x k : M) :=
  ∀ a u, Has k a u → (x ≠ num 0 → Independent L p d v x a) ∧
    (x ≠ num 1 → Independent L p d v x u)

theorem readyDef (c : Chain T h H l X) (p : Finite P b) (d v x : M) :
    Definable (Ready c.series p d v x) := by
  unfold Definable Ready Has Independent LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₂ (relationDef c p d v (offDef d b x))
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

section
variable {read : M → M → Prop}
variable (g : Command.Good c.series (edit p d) read v d)
  (hd : lt d H)
  (evidence : ByValue c.series p d v)
include g hd evidence

theorem readyBy (z : Nat) (k : M) : Ready c.series p d v (num z) k := by
  apply strong_induction_on k (readyDef c p d v (num z))
  intro r prior a u checked
  cases Register.previous checked with
  | seed =>
    exact ⟨fun n => literalBy g hd evidence (nm_free 0 0 z (fun e => n (congrArg num e))),
      fun n => literalBy g hd evidence (nm_free 0 1 z (fun e => n (congrArg num e)))⟩
  | step k a b prev =>
    have ok := prior _ (lt_succ_self k) a b prev
    exact ⟨fun n => successorBy g hd evidence (i := 1) (j := 0) (z := z)
        (fun e => n (congrArg num e)) (fun h => ok.2 (fun e => h (num_inj.mp e))),
      fun n => successorBy g hd evidence (i := 0) (j := 1) (z := z)
        (fun e => n (congrArg num e)) (fun h => ok.1 (fun e => h (num_inj.mp e)))⟩

end

variable (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
  (hd : lt d H)
include g hd

theorem ready (z : Nat) (k : M) : Ready c.series p d v (num z) k :=
  readyBy g hd (byValue g) z k

#print axioms ready
end LTF.TOP3.Command.Env
