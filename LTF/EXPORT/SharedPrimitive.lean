import LTF.EXPORT.SharedOperations
import LTF.EXPORT.SharedGraphLaws

/-! A primitive operation keeps the same allocator for both readings.
All relocation inputs are decidable equalities of closed syntax; the
Hilbert proofs are assembled only after those equalities are checked. -/
namespace LTF.EXPORT.Shared.Primitive
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape
open LTF.B.FromTape.Body.Witness.Index (indices sound)

abbrev N := Environment.natural

def formal (k : Operations.Kind) (z : Nat) : Formula :=
  fromB ((Operations.operation k)
    (⟨z+1,by omega⟩ : Fin (z+3))
    ⟨z+2,by omega⟩ ⟨z,by omega⟩).body

def raw (k : Operations.Kind) (z : Nat) : Formula :=
  fromB (match k with
    | .plus => GraphTemplate.addZ (z+1) (z+2) z (z+3)
    | .times => GraphTemplate.mulZ (z+1) (z+2) z (z+3)
    | .power => GraphTemplate.powZ (z+1) (z+2) z (z+3))

def guard (z : Nat) := conj (N (z+1)) (N (z+2))

def close4 (x y z w : Nat) (p : Formula) := all x (all y (all z (all w p)))

def comparisonNames (k : Operations.Kind) (z : Nat) : Prop :=
  indices id (Operations.close3 0 1 2
    (imp Iterate.Low.guard (iff (Operations.target k) (Operations.source k)))) =
  indices id (Operations.close3 (z+1) (z+2) z
    (imp (guard z) (iff (formal k z) (raw k z))))

def naturalNames (k : Operations.Kind) (z : Nat) : Prop :=
  indices id (Operations.close3 0 1 2
    (imp (GraphLaws.graph (Operations.operation k) 2) (N 2))) =
  indices id (Operations.close3 (z+1) (z+2) z
    (imp (formal k z) (N z)))

def totalNames (k : Operations.Kind) (z : Nat) : Prop :=
  indices id (Operations.close3 0 1 2 (GraphLaws.total (Operations.operation k))) =
  indices id (Operations.close3 (z+1) (z+2) z
    (imp (guard z) (ex z (conj (N z) (formal k z)))))

def uniqueNames (k : Operations.Kind) (z w : Nat) : Prop :=
  indices id (close4 0 1 2 3
    (imp (GraphLaws.graph (Operations.operation k) 2)
      (imp (GraphLaws.graph (Operations.operation k) 3) (eq 3 2)))) =
  indices id (close4 (z+1) (z+2) z w
    (imp (formal k z) (imp ((formal k z).change z w) (eq w z))))

structure Names (k : Operations.Kind) (z w : Nat) : Prop where
  comparison : comparisonNames k z
  natural : naturalNames k z
  total : totalNames k z
  unique : uniqueNames k z w

private instance (k : Operations.Kind) (z : Nat) : Decidable (comparisonNames k z) := by
  unfold comparisonNames
  infer_instance

private instance (k : Operations.Kind) (z : Nat) : Decidable (naturalNames k z) := by
  unfold naturalNames
  infer_instance

private instance (k : Operations.Kind) (z : Nat) : Decidable (totalNames k z) := by
  unfold totalNames
  infer_instance

private instance (k : Operations.Kind) (z w : Nat) : Decidable (uniqueNames k z w) := by
  unfold uniqueNames
  infer_instance

/-- This evaluates only finite formulas and their bound-name indices. -/
def check (k : Operations.Kind) (z w : Nat) : Bool :=
  decide (comparisonNames k z ∧ naturalNames k z ∧ totalNames k z ∧ uniqueNames k z w)

theorem namesOfCheck {k : Operations.Kind} {z w : Nat} (h : check k z w = true) :
    Names k z w := by
  have a : comparisonNames k z ∧ naturalNames k z ∧ totalNames k z ∧ uniqueNames k z w :=
    of_decide_eq_true h
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩

structure Facts (k : Operations.Kind) (z w : Nat) where
  comparison : Contexts.Both (conj (N (z+1)) (N (z+2))) (formal k z) (raw k z)
  natural : Tree (imp (formal k z) (N z))
  total : Tree (imp (conj (N (z+1)) (N (z+2)))
    (ex z (conj (N z) (formal k z))))
  unique : Tree (imp (formal k z) (imp ((formal k z).change z w) (eq w z)))

private def canonicalComparison (k : Operations.Kind) :
    Tree (imp Iterate.Low.guard (iff (Operations.target k) (Operations.source k))) := by
  have h : Seq [Iterate.Low.guard] Iterate.Low.guard := Seq.top
  have forward : Seq [Iterate.Low.guard] (imp (Operations.target k) (Operations.source k)) :=
    (Seq.mp.liftTree (Operations.canonical k).reverse).mp h
  have backward : Seq [Iterate.Low.guard] (imp (Operations.source k) (Operations.target k)) :=
    (Seq.mp.liftTree (Operations.canonical k).forward).mp h
  exact (Seq.pair forward backward).intro.proof

private def canonicalNatural (k : Operations.Kind) :
    Tree (imp (GraphLaws.graph (Operations.operation k) 2) (N 2)) :=
  match k with
  | .plus => GraphLaws.additionNatural
  | .times => GraphLaws.multiplicationNatural
  | .power => GraphLaws.exponentiationNatural

private def canonicalTotal (k : Operations.Kind) :
    Tree (GraphLaws.total (Operations.operation k)) :=
  match k with
  | .plus => GraphLaws.additionTotal
  | .times => GraphLaws.multiplicationTotal
  | .power => GraphLaws.exponentiationTotal

private def canonicalForwardUnique (k : Operations.Kind) :
    Tree (GraphLaws.unique (Operations.operation k)) :=
  match k with
  | .plus => GraphLaws.additionUnique
  | .times => GraphLaws.multiplicationUnique
  | .power => GraphLaws.exponentiationUnique

private def canonicalUnique (k : Operations.Kind) :
    Tree (imp (GraphLaws.graph (Operations.operation k) 2)
      (imp (GraphLaws.graph (Operations.operation k) 3) (eq 3 2))) := by
  let Γ := [GraphLaws.graph (Operations.operation k) 3,
    GraphLaws.graph (Operations.operation k) 2]
  have left : Seq Γ (GraphLaws.graph (Operations.operation k) 2) := Seq.top.weak
  have right : Seq Γ (GraphLaws.graph (Operations.operation k) 3) := Seq.top
  have e : Seq Γ (eq 2 3) :=
    ((Seq.mp.liftTree (canonicalForwardUnique k)).mp left).mp right
  have opposite : Seq Γ (eq 3 2) := by
    have n : Seq (neg (eq 3 2)::Γ) (neg (eq 3 2)) := Seq.top
    have no : Seq (neg (eq 3 2)::Γ) (neg (eq 3 3)) := eqMove e.weak n rfl
    exact Seq.raa (Seq.ax (.refl 3)) no
  exact opposite.intro.intro.proof

private def place4 {p q : Formula} (x y z w : Nat) (proof : Tree p)
    (names : indices id (close4 0 1 2 3 p) =
      indices id (close4 x y z w q)) : Tree q := by
  have allNames : Tree (close4 0 1 2 3 p) :=
    Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 2 (Tree.generalize 3 proof)))
  have converted : Tree (close4 x y z w q) := (sound names).mp allNames
  exact converted.specSelf.specSelf.specSelf.specSelf

def ofNames (k : Operations.Kind) (z w : Nat) (names : Names k z w) : Facts k z w where
  comparison := by
    have packed : Tree (imp (guard z) (iff (formal k z) (raw k z))) :=
      Operations.place3 (z+1) (z+2) z (canonicalComparison k) names.comparison
    have h : Seq [guard z] (iff (formal k z) (raw k z)) :=
      (Seq.mp.liftTree packed).mp Seq.top
    exact ⟨h.first.intro.proof,h.second.intro.proof⟩
  natural := Operations.place3 (z+1) (z+2) z (canonicalNatural k) names.natural
  total := Operations.place3 (z+1) (z+2) z (canonicalTotal k) names.total
  unique := place4 (z+1) (z+2) z w (canonicalUnique k) names.unique

#check Facts
#check check
#print axioms namesOfCheck
#print axioms ofNames
end LTF.EXPORT.Shared.Primitive
