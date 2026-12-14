import LTF.TOP3.PayBound
import LTF.SUPPLY.OutputInduction
import LTF.SUPPLY.NumericInstance

/-! T3-R. Explicit definability of the reserve for arithmetic games.
This is the collection predicate for a whole internal interval, and
the same predicates are used in simultaneous formation induction. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source

private theorem inputDef :
    Definable₄ (fun a d e (_ : M) => Input a d e) := by
  unfold Definable₄ Input high History.beta Names.ord Gets S
  repeat' first
    | apply Assignment.dpLookup
    | apply H.dp_drops
    | apply dt_pair
    | apply dt_add
    | apply dt_mul
    | apply dt_pow
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem dpInput {n : Nat} {f g h : (Fin n → M) → M}
    (hf : DT f) (hg : DT g) (hh : DT h) :
    DP (fun e => Input (f e) (g e) (h e)) :=
  app₄ inputDef hf hg hh hh

private theorem roomDef :
    Definable₄ (fun e p b (_ : M) => Room e p b) := by
  unfold Definable₄ Room Assignment.Admissible Tower.names
  repeat' first
    | apply app₂ FiniteGraph.domainDef
    | apply Assignment.dpLookup
    | apply dp_all
    | apply dp_imp
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem dpRoom {n : Nat} {f g h : (Fin n → M) → M}
    (hf : DT f) (hg : DT g) (hh : DT h) :
    DP (fun e => Room (f e) (g e) (h e)) :=
  app₄ roomDef hf hg hh hh

theorem positiveDef : Definable₂ (Pos (M := M)) := SUPPLY.MatrixLeaves.positiveDef
theorem negativeDef : Definable₂ (Neg (M := M)) := SUPPLY.Output.negativeDef

theorem dpResponse {n : Nat} {f g : (Fin n → M) → M} {R : (Fin n → M) → Prop}
    (hf : DT f) (hg : DT g) (hr : DP R) :
    DP (fun e => Response (f e) (g e) (R e)) :=
  dp_and (dp_imp hr (app₂ positiveDef hg hf)) (dp_imp (dp_not hr) (app₂ negativeDef hg hf))

theorem claimDef (a d q y : M) :
    Definable₂ (fun i => ClaimAt (S d) (pair i a) q (Holds y (pair i a))) := by
  unfold Definable₂ ClaimAt
  repeat' first
    | apply dpInput
    | apply dpRoom
    | apply dpResponse
    | apply app₂ SUPPLY.Output.holdsDef
    | apply dp_all
    | apply dp_imp
    | apply dt_pair
    | apply dt_var
    | apply dt_const

/-- Once an accurate table has a mark, its sign agrees with Holds,
independently of the cutoff in that predicate. -/
theorem available (force : Large (Force c a (Holds c a))) :
    Cell c a (Holds c a) := by
  refine ⟨force,?_⟩
  intro B s u acc hc ha seen
  refine ⟨?_,fun yes => SUPPLY.Numeric.holdsAtAvailable yes acc hc ha seen⟩
  intro hit
  refine ⟨B,hc,ha,?_⟩
  intro t _ v _ cl
  obtain ⟨marked,eq⟩ := H.agree acc cl hc ha seen
  exact ⟨marked,eq.mpr hit⟩

def TermOK (x d : M) := ∀ j z, Fresh d j z →
  ∃ p, Derived program (termRow x d j z p) ∧
    ∀ a, Drops a d (num 0) → ∃ v, Evaluates x a v ∧ Graph d a p z v

def MatrixOK (x d : M) := ∃ p, Derived program (matrixRow x d p) ∧
  ∀ a, Drops a d (num 0) →
    Large (Force x a (Holds x a)) ∧ Claim d a p (Holds x a)

theorem termDef : Definable₂ (TermOK (M := M)) := by
  have der := derivedDef (M := M) program
  unfold Definable₂ TermOK Fresh high le termRow Evaluates Graph Large GraphAt
    History.beta Names.ord
  repeat' first
    | apply app₁ der
    | apply dpInput
    | apply dpRoom
    | apply dpResponse
    | apply Assignment.dpLookup
    | apply H.dp_drops
    | apply dp_tb
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_add
    | apply dt_pow
    | apply dt_var
    | apply dt_const

theorem matrixDef : Definable₂ (MatrixOK (M := M)) := by
  have der := derivedDef (M := M) program
  unfold Definable₂ MatrixOK matrixRow Claim Large Force Value ClaimAt
  repeat' first
    | apply app₁ der
    | apply dpInput
    | apply dpRoom
    | apply dpResponse
    | apply app₂ SUPPLY.Output.holdsDef
    | apply H.dp_drops
    | apply dp_closed
    | apply dp_mark
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

#print axioms claimDef
#print axioms termDef
#print axioms matrixDef
end LTF.TOP3.Signs
