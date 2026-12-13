import LTF.LA34.Diagram
import LTF.LA34.Collapse

namespace LTF.LA34
open LTF.A.Model LTF.Endpoint
variable {M : Type} [Ops M] [IsPA M]

theorem defaultIn (ρ : Fin 6 → M) : domain ρ (num 1) := oneWell _

theorem truthAt (ρ : Fin 6 → M) (c : M) :
    sat (ext c ρ) Signs.truth ↔ ValidAt (domain ρ) c :=
  truthOfEmptySim noSim ρ c

#print axioms truthAt
end LTF.LA34
