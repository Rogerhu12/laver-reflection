import LTF.CHOICE.LiftLimit
import LTF.CHOICE.CollapseTransfer

/-! A partial elementary action on the two coded orders. Outside
the source rank the ambient operation can be arbitrary. Only the
carriers, order graphs and two heights must be matched. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {Y : Type} {s : Y → Y → Prop} {I J : Y → X} {F : X → X}
  {L : Poset r} {β η : X}

structure Action (s : Y → Y → Prop) (I J : Y → X) (F : X → X)
    (P L : Poset r) (β η : X) : Prop where
  initial : Initial s r I
  tv : Collapse.TVMap s r J
  original : ∀ z, F (I z) = J z
  height : ∃ z, I z = β ∧ J z = η
  carrier : ∃ z, I z = P.base ∧ J z = L.base
  order : ∃ z, I z = P.graph ∧ J z = L.graph

namespace Action
variable (E : Action s I J F P L β η)

include E in
theorem send {a b x : X} (e : ∃ z, I z = a ∧ J z = b) (m : r x a) : r (F x) b := by
  obtain ⟨z,rfl,rfl⟩ := e
  obtain ⟨u,rfl⟩ := E.initial.down z x m
  rw [E.original]
  exact (E.tv.edge _ _).mp ((E.initial.edge _ _).mpr m)

def image (x : P.Cond) : L.Cond := ⟨F x.val,E.send E.carrier x.property⟩

def stage (i : Sites r β) : Sites r η := ⟨F i.val,E.send E.height i.property⟩

include E in
theorem source (x : P.Cond) : ∃ a, I a = x.val := by
  obtain ⟨z,e,_⟩ := E.carrier
  exact E.initial.down z _ (by rw [e]; exact x.property)

theorem mono {p q : P.Cond} (l : P.order.le p q) : L.order.le (E.image p) (E.image q) := by
  obtain ⟨a,h⟩ := E.source p
  obtain ⟨b,k⟩ := E.source q
  obtain ⟨g,u,v⟩ := E.order
  change Reads r L.graph (F p.val) (F q.val)
  rw [← v,← h,← k,E.original,E.original]
  apply (E.tv.readsAt _ _ _).mp
  apply (Stock.initialRead E.initial).mpr
  rw [u,h,k]
  exact l

theorem trim (A : FullLimit P β) (B : FullLimit L η) (S : Collapse.Sets r)
    (i : Sites r β) (p : P.Cond) :
    ((B.cut (E.stage i)).down (E.image p)).val = F ((A.cut i).down p).val := by
  obtain ⟨a,h⟩ := E.source p
  obtain ⟨b,k⟩ := E.source ⟨_,A.lowerMem i p⟩
  obtain ⟨z,m,_⟩ := E.height
  obtain ⟨u,l⟩ := E.initial.down z i.val (by rw [m]; exact i.property)
  change I b = ((A.cut i).down p).val at k
  apply (B.trim (E.stage i) (E.image p)).unique S
  change Stock.Trim r (F i.val) (F p.val) (F ((A.cut i).down p).val)
  rw [← l,← h,← k,E.original,E.original,E.original]
  apply (Stock.trimImage E.initial E.tv).mp
  rw [l,h,k]
  exact A.trim i p

end Action
#print axioms Action.trim
end LTF.CHOICE.Lift.Iteration
