import LTF.CHOICE.Scope
import LTF.CHOICE.Check

/-! Natural numbers are the members common to the inductive sets.
The statements concern every element of the internal omega. -/
namespace LTF.CHOICE.Arithmetic
open G
variable {X : Type} {r : X → X → Prop} (B : Base r) {x y t : X}

def Natural (r : X → X → Prop) (x : X) := ∀ t, InductiveSet r t → r x t

theorem natDef : Unary r (Natural r) := by
  intro Γ instScope v hv
  unfold Natural
  apply TypedPure.all
  apply TypedPure.imp
  · unfold InductiveSet EmptyAt Next
    scope_pure
  exact .mem (.wk hv) .top

include B

theorem zero (e : EmptyAt r x) : Natural r x := by
  intro s h
  obtain ⟨u,k,d⟩ := h.1
  rw [B.ext x u (fun z => iff_of_false (e z) (d z))]
  exact k

theorem succ (n : Natural r x) (h : Next r x y) : Natural r y := by
  intro s d
  obtain ⟨u,k,v⟩ := d.2 x (n s d)
  rw [B.ext y u (fun z => (h z).trans (v z).symm)]
  exact k

theorem natInduct (ind : InductiveSet r t) {Q : X → Prop} (d : TypedPure r id Q)
    (base : ∀ z, EmptyAt r z → Q z)
    (step : ∀ a, Natural r a → Q a → ∀ b, Next r a b → Q b)
    (n : Natural r x) : Q x := by
  obtain ⟨s,k⟩ := B.sep _ (.both (natDef .root) d) t
  have good : InductiveSet r s := by
    constructor
    · obtain ⟨z,m,h⟩ := ind.1
      exact ⟨z,(k _).mpr ⟨m,zero B h,base z h⟩,h⟩
    intro a e
    obtain ⟨m,na,l⟩ := (k a).mp e
    obtain ⟨b,i,h⟩ := ind.2 _ m
    exact ⟨b,(k _).mpr ⟨i,succ B na h,step a na l b h⟩,h⟩
  exact ((k _).mp (n s good)).2.2

theorem below (ind : InductiveSet r t) (n : Natural r x) (m : r y x) :
    Natural r y := by
  let Q := fun a => ∀ z, r z a → Natural r z
  have d : TypedPure r id Q := by
    unfold Q
    apply TypedPure.all
    exact .imp (.mem .top (.wk .root)) (natDef .top)
  suffices Q x from this y m
  refine natInduct B ind d (fun _ e _ h => (e _ h).elim) ?_ n
  intro a f h u k z i
  rcases (k z).mp i with l|rfl
  · exact h z l
  exact f

theorem closed (ind : InductiveSet r t) (n : Natural r x) : Closed r x := by
  have d : TypedPure r id (Closed r) := by unfold Closed; scope_pure
  refine natInduct B ind d (fun _ e _ h => (e _ h).elim) ?_ n
  intro a _ k u h z m w i
  apply (h w).mpr
  left
  rcases (h z).mp m with l|l
  · exact k z l w i
  rwa [l] at i

theorem peel (ind : InductiveSet r t) (n : Natural r x) :
    EmptyAt r x ∨ ∃ a, r a x ∧ Next r a x := by
  let Q := fun x => EmptyAt r x ∨ ∃ a, r a x ∧ Next r a x
  have d : TypedPure r id Q := by unfold Q EmptyAt Next; scope_pure
  exact natInduct B ind d (fun _ h => .inl h)
    (fun a _ _ _ h => .inr ⟨a,(h a).mpr (.inr rfl),h⟩) n

theorem omega (ind : InductiveSet r t) : Row r (Natural r) := by
  obtain ⟨s,k⟩ := B.sep _ (natDef .root) t
  exact ⟨s,fun z => (k z).trans ⟨And.right,fun h => ⟨h t ind,h⟩⟩⟩

#print axioms peel
end LTF.CHOICE.Arithmetic
