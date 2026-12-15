import LTF.CHOICE.Scope
import LTF.CHOICE.TapeHierarchy

/-! Collect witnesses without choosing a representative at each
argument. The set of all least-level witnesses for one argument is
unique, so its image exists by replacement. -/
namespace LTF.CHOICE.Henkin.ZFData
open G Poset
variable {X : Type} {r : X → X → Prop}
variable {x y a b i j z t f g u v : X}
variable {F : X → X → Prop}

def Lowest (r : X → X → Prop) (F : X → X → Prop) (x y : X) :=
  F x y ∧ ∃ u, LevelAt r y u ∧ ∀ z v, F x z → LevelAt r z v → Sub r u v

def Fibre (r : X → X → Prop) (F : X → X → Prop) (x a : X) :=
  ∀ y, r y a ↔ Lowest r F x y

theorem lowestPure (d : Binary r F) : Binary r (Lowest r F) := by
  intro Γ instScope x y hx hy
  unfold Lowest
  apply TypedPure.both (d hx hy)
  apply TypedPure.ex
  apply TypedPure.both (levelPure (.wk hy) .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (d (.wk (.wk (.wk hx))) (.wk .top))
    (.imp (levelPure (.wk .top) .top) (subPure (.wk (.wk .top)) .top))

theorem fibrePure (d : Binary r F) : Binary r (Fibre r F) := by
  intro Γ instScope x a hx ha
  unfold Fibre
  apply TypedPure.all
  exact .iff' (.mem .top (.wk ha)) (lowestPure d (.wk hx) .top)

variable (D : ZFData r)
include D

theorem lowest (d : Binary r F) (hit : ∃ y, F x y) : ∃ y, Lowest r F x y := by
  let Q := fun u => ∃ z, F x z ∧ LevelAt r z u
  have pureQ : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    exact .both (d (.param x) .top) (levelPure .top (.wk .root))
  obtain ⟨a,m⟩ := hit
  obtain ⟨l,h⟩ := D.levelled a
  obtain ⟨u,⟨y,k,g⟩,minimal⟩ := D.sets.rows.minimum
    (D.sep Q pureQ) (foundedW D.foundation l) ⟨a,m,h⟩
  refine ⟨y,k,u,g,?_⟩
  intro z v w e
  exact Classical.byContradiction fun bad => minimal v (D.less e g bad) ⟨z,w,e⟩

theorem fibre (d : Binary r F) (x : X) : ∃ a, Fibre r F x a := by
  by_cases hit : ∃ y, F x y
  · obtain ⟨y,m⟩ := hit
    obtain ⟨u,h⟩ := D.levelled y
    obtain ⟨p,k⟩ := D.power u
    obtain ⟨a,l⟩ := D.sep _ (lowestPure d (.param x) .root) p
    refine ⟨a,fun z => (l z).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
    obtain ⟨v,g,b⟩ := t.2
    exact (k z).mpr (fun i j => b y u m h i (D.contained g i j))
  obtain ⟨a,h⟩ := D.empty
  exact ⟨a,fun y => iff_of_false (h y) (fun t => hit ⟨y,t.1⟩)⟩

theorem collect : Collect r := by
  intro F d a
  have functional : FunctionalOn r (Fibre r F) a := by
    intro x _
    obtain ⟨b,h⟩ := D.fibre d x
    exact ⟨b,h,fun c g => D.ext _ _ (fun z => (g z).trans (h z).symm)⟩
  obtain ⟨b,h⟩ := D.repl _ (fibrePure d) a functional
  obtain ⟨u,k⟩ := D.union b
  refine ⟨u,?_⟩
  intro x m hit
  obtain ⟨y,t⟩ := D.lowest d hit
  obtain ⟨c,g⟩ := D.fibre d x
  exact ⟨y,(k y).mpr ⟨c,(h c).mpr ⟨x,m,g⟩,(g y).mpr t⟩,t.1⟩

theorem base : Base r := ⟨D.sets,D.collect⟩

#print axioms base
end LTF.CHOICE.Henkin.ZFData

namespace LTF.CHOICE.Henkin
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {s : M}

theorem base (hs : Consistent s) : Base (table hs).raw.mem := (data hs).base

#print axioms base
end LTF.CHOICE.Henkin
