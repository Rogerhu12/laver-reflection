import LTF.TOP2.Interface
import LTF.TOP2.TableGroundCuts

/-!
# Pairing and three literal separation tests at the original witnesses

The range test lets each limit level bound all assignments into itself.
The two remaining tests first produce a least language and then both
tables. The language is selected only once per internal width.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (Pair InOmega)
open LTF.H6.Rank (Stage)
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)

variable {α : Type} {r : α → α → Prop} {n V W l t : α}

def carrierMatrices : List B.Fm :=
  Assignments.rangeMatrix.body :: groundMatrices

theorem carrierMatrices_length : carrierMatrices.length = 3 := rfl

def CarrierSeparation (r : α → α → Prop) :=
  ∀ p ∈ carrierMatrices, B.Valid r (B.ZAx.sep p).form

theorem Table.boxForCarrier (lim : G.Limit r l) (stage : Stage r l V)
    (hn : InOmega r n) (pairs : ∀ x y, ∃ p, Pair r p x y)
    (h : B.Valid r (B.ZAx.sep Assignments.rangeMatrix.body).form) :
    Table.Box r n V V V := by
  intro p s hp hs
  obtain ⟨w,pair⟩ := pairs p s
  have inside := Assignments.inLimit lim stage hn hs h
  exact ⟨w,(rankBound lim stage).pair hp inside pair,pair⟩

theorem tablesOfGrounded (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (pairs : ∀ x y, ∃ p, Pair r p x y) (h : CarrierSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  have bounds := h Assignments.rangeMatrix.body (.head _)
  exact tablesOfGroundBoxes ((rankBound left src).generated hn)
    ((rankBound right tgt).generated hn) (Table.boxForCarrier left src hn pairs bounds)
    (Table.boxForCarrier right tgt hn pairs bounds) (fun p hp => h p (.tail _ hp))

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def GroundInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
      (∀ x y, ∃ p, Pair r p x y) ∧ CarrierSeparation r

theorem GroundInput.ofRows
    (h : ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
      ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
        G.Rows r ∧ CarrierSeparation r) : GroundInput a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,R,rows,tests⟩ := h M σ ctx
  exact ⟨A,r,R,fun x y => rows.op x y,tests⟩

theorem Input.grounded (h : Input a Δ) : GroundInput a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,R,support⟩ := h M σ ctx
  exact ⟨A,r,R,support.pairs,fun p _ => support.separation p⟩

theorem hiddenGrounded (input : GroundInput a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenUsing (C := fun _ r => (∀ x y, ∃ p, Pair r p x y) ∧ CarrierSeparation r)
    (fun _ _ _ h tests _ hn =>
      tablesOfGrounded h.left h.source h.right h.target hn tests.1 tests.2) input P

theorem componentsOfGrounded (input : GroundInput a Δ) (P : Premises a Δ) :
    Components a Δ :=
  componentsFromChoice (hiddenGrounded input P)

end Interface

#print axioms carrierMatrices_length
#print axioms Table.boxForCarrier
#print axioms tablesOfGrounded
#print axioms Interface.GroundInput.ofRows
#print axioms Interface.Input.grounded
#print axioms Interface.hiddenGrounded
#print axioms Interface.componentsOfGrounded
end LTF.TOP2
