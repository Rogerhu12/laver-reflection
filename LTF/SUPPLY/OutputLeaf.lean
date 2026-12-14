import LTF.SUPPLY.OutputUnique

/-! A single arithmetic truth value for a shared primitive-all leaf.
A translated non-Boolean matrix has output neg leaf, so the leaf
itself receives the complement of the source matrix truth value. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M]

def LeafValue (d a leaf : M) : Prop :=
  ∃ c, Derived program (matrixRow c d (unary 2 leaf)) ∧ ¬ Holds c a

variable [IsPA M]

theorem leafAgreement {c u d p a : M}
    (h : Derived program (matrixRow c d p))
    (g : Derived program (matrixRow u d p)) : Holds c a ↔ Holds u a := by
  rw [matrixInjective h g]

theorem leafValue_iff {c d a leaf : M}
    (h : Derived program (matrixRow c d (unary 2 leaf))) :
    LeafValue d a leaf ↔ ¬ Holds c a := by
  constructor
  · rintro ⟨u,hu,no⟩
    rw [← matrixInjective h hu] at no
    exact no
  · exact fun no => ⟨c,h,no⟩

theorem negLeafValue_iff {c d a leaf : M}
    (h : Derived program (matrixRow c d (unary 2 leaf))) :
    (¬ LeafValue d a leaf) ↔ Holds c a := by
  rw [leafValue_iff h]
  constructor
  · exact fun h => Classical.byContradiction (fun no => h no)
  · exact fun h no => no h

theorem holdsDef : Definable₂ (Holds (M := M)) := by
  unfold Definable₂
  have eq : (fun e : Fin 2 → M => Holds (e 0) (e 1)) =
      (fun e : Fin 2 → M => sat e (A.Outer.bdTruth (.var 0) (.var 1))) := by
    funext e
    exact propext (sat_bdTruth e (.var 0) (.var 1)).symm
  rw [eq]
  exact Cutoff.dp_sat (A.Outer.bdTruth (.var 0) (.var 1)) (fun e => e)
    (fun i => dt_var i)

theorem leafDef : Definable₄ (fun d a p (_ : M) => LeafValue d a p) := by
  have der := derivedDef (M := M) program
  have truth := holdsDef (M := M)
  unfold Definable₄ LeafValue matrixRow unary
  repeat' first
    | apply app₁ der
    | apply app₂ truth
    | apply dp_ex
    | apply dp_and
    | apply dp_not
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem dpLeafValue {n : Nat} {d a p : (Fin n → M) → M}
    (hd : DT d) (ha : DT a) (hp : DT p) :
    DP (fun e => LeafValue (d e) (a e) (p e)) :=
  app₄ leafDef hd ha hp (dt_const (num 0))

#print axioms leafAgreement
#print axioms leafValue_iff
#print axioms negLeafValue_iff
#print axioms dpLeafValue
end LTF.SUPPLY.Output
