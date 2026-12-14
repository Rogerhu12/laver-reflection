import LTF.TOP2.Interface
import LTF.TOP2.TableStepCuts

/-!
# The same three selected witnesses from pairing and four tests

The first two matrices construct the language and bound assignments.
The other two construct a table by its reliable partial calculations.
Each matrix is fixed independently of the model and internal width.

Ordered pairs are a separate requirement. On a reading with the usual
row operations they come from the doubleton operation. The earlier
route using seven tests without global pairing remains available.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (Pair InOmega)
open LTF.H6.Rank (Stage)
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)

variable {α : Type} {r : α → α → Prop} {n V W l t : α}

def reliableMatrices : List B.Fm :=
  languageMatrix.body :: Assignments.rangeMatrix.body :: stepMatrices

theorem reliableMatrices_length : reliableMatrices.length = 4 := rfl

def ReliableSeparation (r : α → α → Prop) :=
  ∀ p ∈ reliableMatrices, B.Valid r (B.ZAx.sep p).form

namespace ReliableSeparation

theorem language (h : ReliableSeparation r) :
    B.Valid r (B.ZAx.sep languageMatrix.body).form :=
  h languageMatrix.body (.head _)

theorem range (h : ReliableSeparation r) :
    B.Valid r (B.ZAx.sep Assignments.rangeMatrix.body).form :=
  h Assignments.rangeMatrix.body (.tail _ (.head _))

theorem steps (h : ReliableSeparation r) : StepSeparation r :=
  fun p hp => h p (.tail _ (.tail _ hp))

end ReliableSeparation

theorem tablesOfReliable (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (pairs : ∀ x y, ∃ p, Pair r p x y) (h : ReliableSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  obtain ⟨F,lang⟩ := languageOfSeparation left src hn h.language
  obtain ⟨S,source⟩ := fullTableOfStepTests lang
    (Table.boxAtLimit left src hn lang pairs h.range) h.steps
  obtain ⟨T,target⟩ := fullTableOfStepTests lang
    (Table.boxAtLimit right tgt hn lang pairs h.range) h.steps
  exact ⟨F,S,T,lang,source,target⟩

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def ReliableInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
      (∀ x y, ∃ p, Pair r p x y) ∧ ReliableSeparation r

theorem ReliableInput.ofRows
    (h : ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
      ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
        G.Rows r ∧ ReliableSeparation r) : ReliableInput a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,R,rows,tests⟩ := h M σ ctx
  exact ⟨A,r,R,fun x y => rows.op x y,tests⟩

theorem Input.reliable (h : Input a Δ) : ReliableInput a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,R,support⟩ := h M σ ctx
  exact ⟨A,r,R,support.pairs,fun p _ => support.separation p⟩

theorem hiddenReliable (input : ReliableInput a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenUsing (C := fun _ r => (∀ x y, ∃ p, Pair r p x y) ∧ ReliableSeparation r)
    (fun _ _ _ h tests _ hn =>
      tablesOfReliable h.left h.source h.right h.target hn tests.1 tests.2) input P

theorem componentsOfReliable (input : ReliableInput a Δ) (P : Premises a Δ) :
    Components a Δ :=
  componentsFromChoice (hiddenReliable input P)

end Interface

#print axioms reliableMatrices_length
#print axioms tablesOfReliable
#print axioms Interface.ReliableInput.ofRows
#print axioms Interface.Input.reliable
#print axioms Interface.hiddenReliable
#print axioms Interface.componentsOfReliable
end LTF.TOP2
