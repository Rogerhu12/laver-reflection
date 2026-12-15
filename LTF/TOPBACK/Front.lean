import LTF.TOPBACK.House
import LTF.DESCENT.Initial

/-! Interface for the common moving row. Only the first three
cuts need their own elementary-substructure test. Later iterates
need only a uniformly definable track staying below the source. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}


structure Track (U : World M X) (d : M) (h : X → X)
    (K V : X) (A : M → X → Prop) : Prop where
  defined : Definable₂ (fun i v => A i (U.read v))
  start : A (num 0) K
  step : ∀ i, lt i d → ∀ Y, A i Y → A (S i) (h Y)
  low : ∀ i, le i d → ∀ Y, A i Y → U.mem Y V

structure Front (U : World M X) (d : M) (h : X → X)
    (K V W e : X) (A : M → X → Prop) : Prop where
  ambient : DESCENT.Ambient U
  powers : ∀ x, G.Row U.mem (fun z => G.Sub U.mem z x)
  shift : Elementary U U h
  seedClosed : G.Closed U.mem K
  sourceClosed : G.Closed U.mem V
  targetClosed : G.Closed U.mem W
  seedTV : Reflects U.mem K
  sourceTV : Reflects U.mem V
  targetTV : Reflects U.mem W
  moved : U.mem K (h K)
  inside : U.mem V W
  image : h V = W
  graph : ∀ p, U.mem p e ↔ ∃ x, U.mem x V ∧ Pair U.mem p x (h x)
  track : Track U d h K V A

end LTF.TOPBACK
