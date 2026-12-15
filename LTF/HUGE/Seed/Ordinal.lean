import LTF.HUGE.Seed.Membership

/-! Transitivity, ordinalhood and the limit test are bounded. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {P Q R S : Γ → Prop}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

theorem transitive (d : Name A h k) :
    Parallel A (fun i => Closed r (h i)) (fun i => Closed r (k i)) := by
  unfold Closed
  apply onSet d
  exact .subset .top d.wk

def Ordered (r : X → X → Prop) (a : X) :=
  ∀ i, r i a → ∀ j, r j a → i = j ∨ r i j ∨ r j i

theorem ordered (d : Name A h k) :
    Parallel A (fun i => Ordered r (h i)) (fun i => Ordered r (k i)) := by
  unfold Ordered
  apply onSet d
  apply onSet d.wk
  exact .either (.eq Name.top.wk .top)
    (.either (.mem Name.top.wk .top) (.mem .top Name.top.wk))

theorem ord (d : Name A h k) :
    Parallel A (fun i => Ordinal r (h i)) (fun i => Ordinal r (k i)) := by
  have reindex (x : X) : Ordered r x ↔ ∀ i j, r i x → r j x → i = j ∨ r i j ∨ r j i :=
    ⟨fun g i j m => g i m j,fun g i m j => g i j m⟩
  unfold Ordinal
  apply both (transitive d)
  apply both
  · apply onSet d
    exact .transitive .top
  exact (ordered d).congr (fun i => reindex _) (fun i => reindex _)

theorem limit (d : Name A h k) :
    Parallel A (fun i => Limit r (h i)) (fun i => Limit r (k i)) := by
  unfold Limit
  apply both (ord d)
  apply both (empty d).neg
  apply onSet d
  apply inSet d.wk
  exact .mem Name.top.wk .top

end Parallel

namespace Shift
variable (S : Shift r V W e)
include S
theorem ordinal (h : Reads r e a b) : Ordinal r a ↔ Ordinal r b :=
  Parallel.closed (E := S) (.ord (.param h))
theorem limit (h : Reads r e a b) : Limit r a ↔ Limit r b :=
  Parallel.closed (E := S) (.limit (.param h))
theorem empty (h : Reads r e a b) : EmptyAt r a ↔ EmptyAt r b :=
  Parallel.closed (E := S) (.empty (.param h))
theorem next (h : Reads r e a b) (t : Reads r e x y) : Next r a x ↔ Next r b y :=
  Parallel.closed (E := S) (.next (.param h) (.param t))
theorem subset (h : Reads r e a b) (t : Reads r e x y) : G.Sub r a x ↔ G.Sub r b y :=
  Parallel.closed (E := S) (.subset (.param h) (.param t))

#print axioms limit
end Shift

end LTF.HUGE.Standard.Seed
