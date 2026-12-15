import LTF.GROWTH.Assembly

/-! Two unrestricted witnesses, first the record and then the output.
We need a bound only for the record. The output bound follows from
the matrix of the actual machine, without changing its proof. -/
namespace LTF.GROWTH
open LaverReflection (slot prfTE)
open LTF.Transfer (Graph Proves)
open LTF.A.Model hiding slot
variable {M : Type} [Ops M]

def doubleCode (r : M) := sentenceCode (node 14 (num 0) r)

def Instantiated₃ (p a r : M) := Inst.Cert a (num 3) p (num 3) r

def Valued₃ (r x c z : M) := Holds r (pair z (pair c (pair x (num 0))))

def DoubleWitness : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (p a r q : M),
    Graph (doubleCode r) q → Proves prfTE (doubleCode r) q →
      Instantiated₃ p a r → ∃ l : M, lt (num 0) l ∧
        ∀ η : Fin 33 → M, Trial.Realizes η l → ∀ x, Trial.Fits η x →
          ∃ c z, lt c (η 26) ∧ Valued₃ r x c z

end LTF.GROWTH
