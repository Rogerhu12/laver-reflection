import LTF.DESCENT.TrialClauses
import LTF.TOP2.BranchClause

/-! Arithmetical definability of all four families of logical checks.
The branch itself is also arithmetical, including at nonstandard indices. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model
open LTF.LA2.Checker (opposite arrow equal quant)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
open LTF.TOP2.Branch (Traced Late Read Chosen Must Live Agree)
variable {M : Type} [Ops M] [IsPA M] {V : M → Prop} {k i j a q e f x y : M}

theorem flipDef : Definable₂ (fun k u : M => Flip k (bit u)) := by
  unfold Definable₂ Flip opposite LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem impDef : Definable₂ (fun k u : M => Imp k (bit u)) := by
  unfold Definable₂ Imp arrow LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem everyDef : Definable₂ (fun k u : M => Every k (bit u)) := by
  unfold Definable₂ Every quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₄ changeDef
    | apply dp_bit
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem witnessDef : Definable₂ (fun k u : M => Witness k (bit u)) := by
  unfold Definable₂ Witness fresh S quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₄ changeDef
    | apply dp_bit
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem logicalDef : Definable₂ (fun k u : M => Logical k (bit u)) :=
  dp_and flipDef (dp_and impDef (dp_and everyDef witnessDef))

theorem readDef {P : M → M → Prop} (d : Definable₂ P) : Definable (Read P) := by
  have db : Definable₂ (bit (M := M)) := dp_bit (dt_var 0) (dt_var 1)
  have dl : Definable₂ (Live P) := by
    unfold Live LTF.TOP2.Branch.Agree
    definable
  have dm : Definable₂ (Must P) := by
    unfold Must LTF.TOP2.Branch.Agree
    definable
  have dc : Definable₂ (Chosen P) := by
    unfold Chosen
    definable
  unfold Read
  definable

theorem holdDef (d : Definable V) : Definable₂ (fun q e : M => V (pair q e)) :=
  app₁ d (dt_pair (dt_var 0) (dt_var 1))

#print axioms logicalDef
#print axioms readDef
end LTF.DESCENT.Trial
