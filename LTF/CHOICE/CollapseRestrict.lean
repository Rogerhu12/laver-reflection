import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRepresent

/-! The graph of a lifted map on a fixed set is obtained by evaluating
a single ground graph on names, followed by internal separation. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H)
  {inc move : Y → C.Universe} {K : Y}

theorem evalGraph (S : Sets r) (f : X) :
    ∃ e, ∀ u v, Reads C.mem e u v ↔
      ∃ x y, Reads r f x y ∧ C.eval x = u ∧ C.eval y = v := by
  obtain ⟨t,m,cl⟩ := S.rows.cover f
  let R := fun (_ x y : X) => Reads r f x y
  have dp : Formula₃ r R := by
    intro Γ instScope p x y _ hx hy
    exact TypedPure.reads (.param f) hx hy
  have low : ∀ p x y, R p x y → r x t ∧ r y t := by
    rintro _ x y ⟨a,b,u,v,_,q,o⟩
    have mv := cl _ (cl _ m _ b) _ ((o v).mpr (.inr rfl))
    exact ⟨cl _ mv _ ((q x).mpr (.inl rfl)),cl _ mv _ ((q y).mpr (.inr rfl))⟩
  obtain ⟨e,read⟩ := Lift.relationName C S dp t low
  obtain ⟨p,hp⟩ := C.gen.inhabited
  refine ⟨e,?_⟩
  intro u v
  apply (read _ _).trans
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨p,hp,h⟩⟩

theorem restrictImage (S : Sets r) (I : Initial s C.mem inc)
    (send : ∀ x, s x K → C.mem (move x) (move K)) {f : X}
    (total : ∀ x, s x K → ∃ a b, Reads r f a b ∧ C.eval a = inc x)
    (image : ∀ a b, Reads r f a b → ∀ x, s x K → C.eval a = inc x → C.eval b = move x) :
    ∃ g, MapsTo C.mem g (inc K) (move K) ∧
      ∀ x, s x K → Reads C.mem g (inc x) (move x) := by
  obtain ⟨e,read⟩ := C.evalGraph S f
  have row (x) (mx : s x K) : Reads C.mem e (inc x) (move x) := by
    obtain ⟨a,b,q,h⟩ := total x mx
    exact (read _ _).mpr ⟨a,b,q,h,image a b q x mx h⟩
  have full : ∀ i, C.mem i (inc K) → ∃ y, C.mem y (move K) ∧ Reads C.mem e i y := by
    intro i mi
    obtain ⟨x,rfl⟩ := I.down K i mi
    have mx := (I.edge x K).mpr mi
    exact ⟨move x,send x mx,row x mx⟩
  have det : ∀ i, C.mem i (inc K) → ∀ x y, C.mem x (move K) → C.mem y (move K) →
      Reads C.mem e i x → Reads C.mem e i y → x = y := by
    intro i mi x y _ _ ex ey
    obtain ⟨z,rfl⟩ := I.down K i mi
    have mz := (I.edge z K).mpr mi
    obtain ⟨a,b,q,h,rfl⟩ := (read _ _).mp ex
    obtain ⟨u,v,w,l,rfl⟩ := (read _ _).mp ey
    exact (image a b q z mz h).trans (image u v w z mz l).symm
  obtain ⟨g,m,k⟩ := (LTF.CHOICE.Poset.sets C S).collect (readFormula C.mem e) full det
  exact ⟨g,m,fun x mx => (k _ _).mpr ⟨(I.edge _ _).mp mx,send x mx,row x mx⟩⟩

#print axioms restrictImage
end LTF.CHOICE.Poset.Context
