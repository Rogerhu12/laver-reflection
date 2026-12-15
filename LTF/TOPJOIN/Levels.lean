import LTF.TOPJOIN.Cuts
import LTF.TOPJOIN.Early
import LTF.TOPJOIN.Plan

/-! Time coordinates for the first cut, the source cut and the
graph. A three-step shift leaves space for the cut itself even
when the underlying columns move by a single successor. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}

def height (L : Series T h H l) (i : M) := L.col i (num 0)
def stage (D : M) (a : Nat) := add (mul (num 3) D) (num a)
def floorAt (L : Series T h H l) (D : M) (a : Nat) := height L (stage D a)

theorem numeralLe {a b : Nat} (u : a ≤ b) : le (num a : M) (num b) := by
  rcases Nat.lt_or_eq_of_le u with f|rfl
  · exact le_of_lt (num_lt.mpr f)
  exact le_refl _

theorem stageLe {a b : Nat} (D : M) (u : a ≤ b) : le (stage D a) (stage D b) :=
  add_le_add_left (numeralLe u) _

theorem stageLt {a b : Nat} (D : M) (u : a < b) : lt (stage D a) (stage D b) :=
  add_lt_add_left (num_lt.mpr u) _

theorem stageStep (D : M) (a b : Nat) :
    add (stage D a) (num b) = stage D (a+b) := by
  rw [stage,stage,add_assoc,num_add]

theorem higher (L : Series T h H l) (hi : lt i j) (top : le j l) :
    lt (height L i) (height L j) :=
  (L.edge i j hi top).before (zero_le _) (zero_le _)

theorem highLe (L : Series T h H l) (hi : le i j) (top : le j l) :
    le (height L i) (height L j) := by
  rcases hi with p|rfl
  · exact le_of_lt (higher L p top)
  exact le_refl _

theorem stride (L : Series T h H l) (i : M) (m : Nat)
    (top : le (add i (num m)) l) : le (add (height L i) (num m)) (height L (add i (num m))) := by
  induction m with
  | zero => rw [add_zero,add_zero]; exact le_refl _
  | succ m ih =>
    rw [numeral m,add_succ] at top
    rw [numeral m,add_succ,add_succ]
    apply succ_le_of_lt
    exact lt_of_le_of_lt (ih (le_trans (le_of_lt (lt_succ_self _)) top))
      (higher L (lt_succ_self _) top)

theorem strideAt (L : Series T h H l) (D : M) (a b : Nat)
    (top : le (stage D (a+b)) l) :
    le (add (floorAt L D a) (num b)) (floorAt L D (a+b)) := by
  have z := stride L (stage D a) b (by rw [stageStep]; exact top)
  rw [stageStep] at z
  exact z

theorem plusTwoEq (x : M) : Graph.plusTwo x = add x (num 2) := by
  rw [Graph.plusTwo,S,S,add_assoc,← num_add]

theorem plusSixEq (x : M) : Graph.plusSix x = add x (num 6) := by
  rw [Graph.plusSix,plusTwoEq,plusTwoEq,plusTwoEq,add_assoc,← num_add,add_assoc,← num_add]

theorem raiseCut {a z : M} (w : Graph.Cut g p a u z) (r : le u v) (b : lt v s) :
    Graph.Cut g p a v z :=
  ⟨(slots g p).extend w.1 r b,le_trans w.2.1 r,
    fun j y m t => w.2.2 j y m (le_trans (T.act_mono r) t)⟩

theorem cutAt (L : Series T h H l) (g : Graded P raw rank s) (p : Env.Finite P b)
    (i : M) (top : le (add i (num 3)) l) :
    ∃ x, Graph.Cut g p (height L i) (height L (add i (num 3))) x := by
  let a := height L i
  let u := add a (num 2)
  have limit := (L.front _ top).bound (zero_le _)
  have r : le (S u) (height L (add i (num 3))) := by
    unfold u S
    rw [add_assoc,← num_add]
    exact stride L i 3 top
  have base : le h u := le_trans (L.front _ (le_trans (le_add_right ..) top)).start
    (le_add_right ..)
  obtain ⟨z,t⟩ := Graph.makeCut (d := a) g p (.inr (plusTwoEq _)) base (lt_of_le_of_lt r limit)
  exact ⟨z,raiseCut t r limit⟩

#print axioms cutAt
end LTF.TOPJOIN
