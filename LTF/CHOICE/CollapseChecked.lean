import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseCompare

/-! The internal valuation agrees with canonical ground names,
and with the usual quotient evaluation in the quotient itself. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H)
  (B : Base r) {F : Y}

include C in
theorem checkedValue (I : Initial r s inc) (D : Base s)
    (g : FilterSet P H s inc F) (x : X) :
    val D F (inc (P.checkName B x)) = inc x := by
  obtain ⟨U,mx,cl⟩ := B.rows.cover x
  obtain ⟨K,h⟩ := B.collect (fun x y => P.checkName B x = y) (P.checkDef B) U
  have dp : Formula r (fun a b => P.checkName B b = a) := by
    intro Γ instScope a b ha hb
    exact P.checkDef B hb ha
  obtain ⟨f,_,e⟩ := B.toSets.pack (P := fun a b => P.checkName B b = a) dp K U
  have hit {a} (ma : r a U) : Reads r f (P.checkName B a) a := by
    obtain ⟨w,mw,rfl⟩ := h a ma ⟨_,rfl⟩
    exact (e _ _).mpr ⟨mw,ma,rfl⟩
  apply (valSpec D F _).unique D
  refine ⟨inc f,?_,I.read_up (hit mx)⟩
  intro u v q
  obtain ⟨a,b,rfl,rfl,d⟩ := oldEntry I q
  obtain ⟨_,mb,rfl⟩ := (e _ _).mp d
  constructor
  · intro w p z _
    obtain ⟨c,k,rfl,rfl,m⟩ := oldEntry I z
    obtain ⟨_,i,mi,rfl⟩ := (P.checkRead B _ _ _).mp m
    exact ⟨inc i,I.read_up (hit (cl b mb i mi)),(I.edge _ _).mp mi⟩
  intro w mw
  obtain ⟨i,mi,rfl⟩ := (initialTrace I _ _).mp mw
  obtain ⟨p,hp⟩ := C.gen.inhabited
  exact ⟨_,_,I.read_up ((P.checkRead B b _ _).mpr ⟨p.property,i,mi,rfl⟩),
    (g _).mpr ⟨p,hp,rfl⟩,I.read_up (hit (cl b mb i mi))⟩

theorem selfValue {G : C.Universe} (g : FilterSet P H C.mem (C.check B) G) (x : X) :
    val (C.base B) G (C.check B x) = C.eval x := by
  obtain ⟨U,mx,cl⟩ := B.rows.cover x
  obtain ⟨f,m⟩ := C.nameValues B U
  let V := fun y => ∃ z, Reads C.mem f y z ∧ val (C.base B) G y = z
  let A := fun a => val (C.base B) G (C.check B a) = C.eval a
  have dp : Unary C.mem V := by
    intro Γ instScope y hy
    unfold V
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk hy) .top) (valDef (C.base B) G (.wk hy) .top)
  have trace : ∀ a, r a U → (V (C.check B a) ↔ A a) := by
    intro a ma
    constructor
    · rintro ⟨z,e,h⟩
      obtain ⟨b,_,eq,rfl⟩ := (m _ _).mp e
      rw [C.checkInject B b a eq] at h
      exact h
    exact fun h => ⟨_,(m _ _).mpr ⟨a,ma,rfl,rfl⟩,h⟩
  refine nameInduction (C.initial B) (C.base B) cl dp trace ?_ x mx
  intro a _ ih
  apply C.extensional
  intro z
  apply ((reading (C.initial B) (C.base B) g) z a).trans
  refine Iff.trans ?_ (C.entries z a).symm
  constructor
  · rintro ⟨b,p,hp,e,q⟩
    exact ⟨b,p,hp,e,(ih b _ e).symm.trans q⟩
  rintro ⟨b,p,hp,e,q⟩
  exact ⟨b,p,hp,e,(ih b _ e).trans q⟩

#print axioms checkedValue
#print axioms selfValue
end LTF.CHOICE.Collapse.Valuation
