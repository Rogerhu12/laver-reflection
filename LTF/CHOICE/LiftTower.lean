import LTF.CHOICE.LiftBounds
import LTF.A.Definable

/-! A finite critical sequence in the arithmetic model. We induct
on existence of a condition, so no function choosing conditions at
all stages is required, even for a nonstandard length. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {π : Projection A B} {σ : Projection B C}
  {f : X → Y} {j : Y → Z} {r : Y}

structure Layer (π : Projection A B) (σ : Projection B C) (f : X → Y)
    (j : Y → Z) (r : Y) where
  square : Square π σ f j
  stage : Type
  key : Type
  val : Type
  limit : Type
  label : Type
  tail : Tail σ stage key val
  layout : Layout stage limit Z label
  inaccessible : Inaccessible layout j
  cuts : Prefixes Y stage
  control : Prefixes.Control cuts layout j
  program : Program tail layout (images σ j r)
  internal : ∀ q, tail.index.internal (tail.Extend (images σ j r) q)

theorem Layer.raise (a : Layer π σ f j r) (h : Aligned π f r) :
    ∃ q, σ.down q = r ∧ Aligned σ j q :=
  a.square.lift h a.program (a.inaccessible.support σ r) (a.control.thin σ r) a.internal

open LTF.A.Model
variable {M : Type} [Ops M]

structure Tower (M : Type) [Ops M] where
  carrier : M → Type
  order : ∀ i, Order (carrier i)
  link : ∀ i, Projection (order i) (order (S i))
  image : ∀ i, carrier i → carrier (S i)

namespace Tower
variable (U : Tower M)

def Master (i : M) := ∃ q, Aligned (U.link i) (U.image i) q

def Ready (i : M) := ∀ r, Aligned (U.link i) (U.image i) r →
  Nonempty (Layer (U.link i) (U.link (S i)) (U.image i) (U.image (S i)) r)

theorem advance {i : M} (a : U.Ready i) (h : U.Master i) : U.Master (S i) := by
  obtain ⟨r,f⟩ := h
  obtain ⟨b⟩ := a r f
  obtain ⟨q,_,t⟩ := b.raise f
  exact ⟨q,t⟩

variable [IsPA M]

theorem reach (m : M) (internal : Definable U.Master) (zero : U.Master (num 0))
    (layers : ∀ i, le i m → U.Ready i) : U.Master (S m) := by
  let F := fun i => le i (S m) → U.Master i
  have d : Definable F := dp_imp (dp_or (dp_lt (dt_var 0) (dt_const (S m)))
    (dp_eq (dt_var 0) (dt_const (S m)))) internal
  have step (i : M) (f : F i) : F (S i) := by
    intro h
    have l := lt_of_lt_of_le (lt_succ_self i) h
    exact U.advance (layers _ (lt_succ.mp l)) (f (le_of_lt l))
  exact induction_on (S m) d (fun _ => zero) step (le_refl _)

theorem finiteLift (m : M) (internal : Definable U.Master)
    (start : U.carrier (S (num 0)))
    (fixed : ∀ p, (U.order (S (num 0))).le p (U.image (num 0) ((U.link (num 0)).down p)))
    (mono : ∀ {x y}, (U.order (num 0)).le x y →
      (U.order (S (num 0))).le (U.image (num 0) x) (U.image (num 0) y))
    (layers : ∀ i, le i m → U.Ready i) :
    ∃ q, Aligned (U.link (S m)) (U.image (S m)) q :=
  U.reach m internal ⟨start,alignedOfFixed _ _ fixed mono start⟩ layers

/-- Padding the chosen condition into a longer iteration preserves
the dense comparison at the final two critical levels. -/
theorem pad {i : M} (a : U.Master i) (top : Projection (U.order (S i)) C)
    (pad : ∀ p, ∃ q, top.down q = p) :
    ∃ q, ∀ t x, C.le t q → (U.order i).le ((U.link i).down (top.down t)) x →
      C.DenseBelow t (fun u => (U.order (S i)).le (top.down u) (U.image i x)) := by
  obtain ⟨p,b⟩ := a
  obtain ⟨q,c⟩ := pad p
  refine ⟨q,?_⟩
  intro t x m l
  have k := top.mono m
  rw [c] at k
  exact top.pullDense (D := fun u => (U.order (S i)).le u (U.image i x)) (b _ x k l)

end Tower
#print axioms Tower.finiteLift
#print axioms Tower.pad
end LTF.CHOICE.Lift
