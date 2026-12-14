import LTF.TOP2.BranchPicks
import LTF.TOP2.InterfaceTyped

/-!
# Five terms for the rank and graph names, with K unchanged

The assumption is a positive sign for one formula with five leading
existentials, together with the atomic equalities on the same trace.
The proof extracts terms for both limit indices, both stages and the
function graph. The root contains no language, truth set or assignment
transfer test. It explicitly includes membership of V in W.

Nothing here asserts that the positive root is available, or that
the original K has the required numeral history.
-/
namespace LTF.TOP2.Branch.Witnesses
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.ArithGraph (Scoped conj mem)
open LTF.B.EmbeddingFormula (limit aboveOmega rankStage mapsTo)
open LTF.B.ZFHelpers (andF)
open LTF.L1
open LTF.L1.Rows (env atUn)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3.Reading (index)
open Picks (Has unpair)
open Compile (eval)
variable {M : Type} [Ops M] {v : M → Prop} {θ : Nat → M}

private def eight (a b c d e f g h : Scoped 6) :=
  conj a (conj b (conj c (conj d (conj e (conj f (conj g h))))))

def conditions : Scoped 6 :=
  eight (limit 1) (limit 2) (aboveOmega 1) (mem 1 2)
    (rankStage 1 3) (rankStage 2 4) (mem 3 4) (mapsTo 5 3 4)

def goal : Fm := Picks.closeNames [1,2,3,4,5] conditions.body

def terms (φ : Nat → Term 8) :=
  Picks.fill [1,2,3,4,5] conditions.body φ

theorem first (φ : Nat → Term 8) : terms φ 0 = φ 0 :=
  Picks.untouched [1,2,3,4,5] conditions.body φ 0 (by decide)

variable [IsPA M]

private theorem unpackEight (a b c d e f g h : Scoped 6)
    (s : Traced v (Has Equalities θ (eight a b c d e f g h).body)) :
    Traced v (fun k u => Equalities k u ∧
      Positive θ a.body k u ∧ Positive θ b.body k u ∧
      Positive θ c.body k u ∧ Positive θ d.body k u ∧
      Positive θ e.body k u ∧ Positive θ f.body k u ∧
      Positive θ g.body k u ∧ Positive θ h.body k u) := by
  change Traced v (Has Equalities θ
    (andF a.body (andF b.body (andF c.body (andF d.body
      (andF e.body (andF f.body (andF g.body h.body)))))))) at s
  have t := unpair (unpair (unpair (unpair (unpair (unpair (unpair s))))))
  apply t.map
  rintro k u ⟨⟨⟨⟨⟨⟨⟨⟨eqs,A⟩,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩,H⟩
  exact ⟨eqs,A,B,C,D,E,F,G,H⟩

theorem ranks (s : Traced v (Has Equalities θ conditions.body)) :
    Traced v (Ranks θ) := by
  have t := unpackEight (limit 1) (limit 2) (aboveOmega 1) (mem 1 2)
    (rankStage 1 3) (rankStage 2 4) (mem 3 4) (mapsTo 5 3 4) s
  apply t.map
  rintro k u ⟨eqs,a,b,c,d,e,f,g,h⟩
  exact ⟨eqs,a,b,c,d,e,f,g,h⟩

theorem atNames (φ : Nat → Term 8) (ρ : Fin 8 → M)
    (s : Traced v (Has Equalities (eval φ ρ) goal))
    (matchNames : ∀ i, i < 6 → eval (terms φ) ρ i = θ i) :
    Traced v (Ranks θ) := by
  have t := Picks.unpack [1,2,3,4,5] conditions.body ρ φ s
  exact ranks (Picks.rebase conditions t matchNames)

private def equation (ψ : Nat → Term 8) (i : Nat) : Form 14 :=
  .eq ((ψ i).sub (fun j => .var (param 6 j))) (.var (index 6 i))

private theorem atEquation (ψ : Nat → Term 8) (i : Nat) (σ : Fin 14 → M) :
    sat σ (equation ψ i) ↔ eval ψ (env 6 σ) i = names σ i := by
  rw [equation,sat,val_sub] <;> rfl

def select (ψ : Nat → Term 8) : Form 14 :=
  .and (equation ψ 0) (.and (equation ψ 1) (.and (equation ψ 2)
    (.and (equation ψ 3) (.and (equation ψ 4) (equation ψ 5)))))

theorem selected (ψ : Nat → Term 8) (σ : Fin 14 → M)
    (h : sat σ (select ψ)) : ∀ i, i < 6 → eval ψ (env 6 σ) i = names σ i := by
  simp only [select,sat_and,atEquation] at h
  intro i low
  have few : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases few with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

variable {Γ : Context 8} {w : Form 9} {φ : Nat → Term 8}

theorem available (ψ : Nat → Term 8) : Proof Γ (hide 8 6 (select ψ)) := by
  apply I.consequence
  intro N _ _ ρ _
  let x := eval ψ ρ
  simp only [hide,sat_ex]
  refine ⟨x 0,x 1,x 2,x 3,x 4,x 5,?_⟩
  simp only [select,sat_and,atEquation]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def chosen (φ : Nat → Term 8) (Γ : Context 8) :=
  select (terms φ) :: Top.raised Γ 6

def Root (w : Form 9) (φ : Nat → Term 8) (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    Traced (signal w ρ) (Has Equalities (eval φ ρ) goal)

theorem input (h : Root w φ Γ) : Input w (chosen φ Γ) := by
  intro N _ _ σ ctx
  have rest : SatCtx σ (Top.raised Γ 6) := fun _ p => ctx _ (.tail _ p)
  have t := h N (env 6 σ) (Interface.Typed.raisedSat 6 σ rest)
  exact atNames φ (env 6 σ) t (selected (terms φ) σ (ctx _ (.head _)))

/-- Set-language slot 4 is W. Its computed name is also
the parameter of the lower-domain predicate in Branch.levels. -/
def display (w : Form 9) (φ : Nat → Term 8) := levels w (terms φ 4)

theorem boundary (w : Form 9) (φ : Nat → Term 8) :
    Proof (chosen φ Γ) (Rows.un 6 (display w φ).raw 1) := by
  apply I.consequence
  intro N _ _ σ ctx
  have value : val (env 6 σ) (terms φ 4) = σ 1 :=
    selected (terms φ) σ (ctx _ (.head _)) 4 (by decide)
  apply (LTF.L1.Rows.atUn 6 σ (display w φ).raw 1).mpr
  rw [← value]
  exact raw w (terms φ 4) (env 6 σ)

theorem inside (h : Root w φ Γ) :
    Proof (chosen φ Γ) (Top.member (display w φ) 6 2 1) := by
  apply I.consequence
  intro N _ _ σ ctx
  exact Ranks.part w (terms φ 4) σ (input h N σ ctx) (mem 3 4) (fun _ _ d => d.inside)

theorem premises (h : Root w φ Γ) :
    Interface.Premises (display w φ) (chosen φ Γ) :=
  (input h).premises (terms φ 4)

#print axioms atNames
#print axioms available
#print axioms input
#print axioms boundary
#print axioms inside
#print axioms premises
end LTF.TOP2.Branch.Witnesses
