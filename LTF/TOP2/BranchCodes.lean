import LTF.TOP2.BranchPosition
import LTF.LA2.Checker

/-!
# From a signed address to the original command code

An address is an index in the list of decisions. The command evaluated
there uses the literal logical constructors. Free names and binding
indices occupy disjoint slots. Different atomic formulas can address
the same decision, but then their two command operands also agree.
-/
namespace LTF.TOP2.Branch.Raw
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.LA2.Checker (equal opposite arrow quant)
variable {M : Type} [Ops M]

def name (x : M) := pair (num 1) x
def binder (i : Nat) : M := pair (num 0) (num i)

def compile : Fm → (Nat → M) → M
  | .eq i j, φ => equal (φ i) (φ j)
  | .mem i j, φ => LTF.H.pack 1 [φ i,φ j]
  | .neg p, φ => opposite (compile p φ)
  | .imp p q, φ => arrow (compile p φ) (compile q φ)
  | .all i p, φ => quant (binder i) (compile p (setAt φ i (binder i)))

def run (p : Fm) (θ : Nat → M) := compile p (name ∘ θ)

theorem atUpdate (p : Fm) (θ : Nat → M) (i : Nat) (x : M) :
    run p (setAt θ i x) = compile p (setAt (name ∘ θ) i (name x)) := by
  apply congrArg (compile p)
  funext j
  by_cases h : j = i <;> simp [setAt,h]

theorem congrCompile (p : Fm) {φ ψ : Nat → M}
    (same : ∀ i, i < span p → φ i = ψ i) : compile p φ = compile p ψ := by
  induction p generalizing φ ψ with
  | eq i j | mem i j =>
    simp only [span] at same
    rw [compile,compile,same i (by omega),same j (by omega)]
  | neg p ih => rw [compile,compile,ih same]
  | imp p q ih jh =>
    simp only [span] at same
    rw [compile,compile,ih (φ := φ) (ψ := ψ) (fun j h => same j (by omega)),
      jh (φ := φ) (ψ := ψ) (fun j h => same j (by omega))]
  | all i p ih =>
    rw [compile,compile]
    apply congrArg (quant (binder i))
    apply ih
    intro j h
    simp only [span] at same
    simp only [setAt,same j (by omega)]

variable [IsPA M]

theorem separate (i : Nat) (x : M) : binder i ≠ name x := by
  intro e
  have h : 0 = 1 := num_inj.mp (pair_inj e).1
  contradiction

theorem nameInj {x y : M} (e : name x = name y) : x = y := (pair_inj e).2

theorem components {a b : Nat} {x y z w : M} :
    atom a x y = atom b z w ↔ a = b ∧ x = z ∧ y = w := by
  constructor
  · intro h
    obtain ⟨e,f⟩ := pair_inj h
    exact ⟨num_inj.mp e,pair_inj f⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private def composite (p : Fm) (θ : Nat → M) :=
  atom 2 (num p.code) (SourcePA.block (fun i : Fin (span p) => θ i.val))

private theorem matching {p q : Fm} {θ η : Nat → M} (h : composite p θ = composite q η) :
    run p θ = run q η := by
  obtain ⟨_,e,d⟩ := components.mp h
  have same := Fm.code_inj.mp (num_inj.mp e)
  subst q
  have t := SourcePA.block_inj d
  apply congrCompile
  intro i hi
  exact congrArg name (congrFun t ⟨i,hi⟩)

private def Code (a c : M) :=
  (∃ x y, a = atom 0 x y ∧ c = equal (name x) (name y)) ∨
  (∃ x y, a = atom 1 x y ∧ c = LTF.H.pack 1 [name x,name y]) ∨
  ∃ p θ, a = composite p θ ∧ c = run p θ

omit [IsPA M] in
private theorem code (p : Fm) (θ : Nat → M) : Code (address p θ) (run p θ) := by
  cases p with
  | eq i j => exact .inl ⟨θ i,θ j,rfl,rfl⟩
  | mem i j => exact .inr (.inl ⟨θ i,θ j,rfl,rfl⟩)
  | neg p => exact .inr (.inr ⟨.neg p,θ,rfl,rfl⟩)
  | imp p q => exact .inr (.inr ⟨.imp p q,θ,rfl,rfl⟩)
  | all i p => exact .inr (.inr ⟨.all i p,θ,rfl,rfl⟩)

private theorem unique {a c d : M} (first : Code a c) (second : Code a d) : c = d := by
  rcases first with ⟨x,y,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩ | ⟨p,θ,rfl,rfl⟩ <;>
    rcases second with ⟨z,w,e,rfl⟩ | ⟨z,w,e,rfl⟩ | ⟨q,η,e,rfl⟩
  · obtain ⟨_,rfl,rfl⟩ := components.mp e
    rfl
  · have t := (components.mp e).1
    contradiction
  · have t := (components.mp e).1
    contradiction
  · have t := (components.mp e).1
    contradiction
  · obtain ⟨_,rfl,rfl⟩ := components.mp e
    rfl
  · have t := (components.mp e).1
    contradiction
  · have t := (components.mp e).1
    contradiction
  · have t := (components.mp e).1
    contradiction
  · exact matching e

theorem determined {p q : Fm} {θ η : Nat → M} (h : address p θ = address q η) :
    run p θ = run q η :=
  unique (code p θ) (by rw [h]; exact code q η)

#print axioms atUpdate
#print axioms congrCompile
#print axioms determined
end LTF.TOP2.Branch.Raw
