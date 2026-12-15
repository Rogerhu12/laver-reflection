import LTF.CHOICE.CollapseRecovery
import LTF.CHOICE.CollapseLocal

/-! The generic filter, its union, and a full old column of that union
are all seen inside the quotient. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d K L v j A : X}

theorem checkedFilter :
    Row C.mem (fun z => ∃ p : P.Cond, H p ∧ C.check B p.val = z) := by
  obtain ⟨b,cover⟩ := B.collect (fun x y => P.checkName B x = y) (P.checkDef B) P.base
  have dp : Binary r (fun a p => P.checkName B p = a) := by
    intro Γ instScope a p ha hp
    exact P.checkDef B hp ha
  obtain ⟨F,read⟩ := nameSet C (R := fun a p => P.checkName B p = a) dp b
  refine ⟨F,?_⟩
  intro z
  apply (read z).trans
  constructor
  · rintro ⟨a,_,eq,p,hp,rfl⟩
    exact ⟨p,hp,eq⟩
  rintro ⟨p,hp,eq⟩
  obtain ⟨a,ma,rfl⟩ := cover p.val p.property ⟨_,rfl⟩
  exact ⟨_,ma,eq,p,hp,rfl⟩

theorem filterGraph :
    ∃ G, ∀ i y, Reads C.mem G i y ↔
      ∃ p : P.Cond, H p ∧ ∃ k x, Reads r p.val k x ∧ C.check B k = i ∧ C.check B x = y := by
  obtain ⟨F,h⟩ := C.checkedFilter B
  obtain ⟨G,g⟩ := C.union F
  refine ⟨G,?_⟩
  intro i y
  constructor
  · rintro ⟨z,m,o⟩
    obtain ⟨u,mu,mz⟩ := (g _).mp m
    obtain ⟨p,hp,rfl⟩ := (h u).mp mu
    obtain ⟨k,x,e,v,q⟩ := oldEntry (C.initial B)
      (show Reads C.mem (C.check B p.val) i y from ⟨z,mz,o⟩)
    exact ⟨p,hp,k,x,q,e,v⟩
  rintro ⟨p,hp,k,x,e,rfl,rfl⟩
  obtain ⟨z,m,o⟩ := (C.initial B).read_up e
  exact ⟨z,(g z).mpr ⟨_,(h _).mpr ⟨p,hp,rfl⟩,m⟩,o⟩

theorem collapsedColumn (h : Presents r d K L P) (reg : Regular r d)
    (keys : Product r d v K) (mj : r j v)
    (allowed : ∀ y, r y A → ∀ i k, r i d → OP r i j k → Reads r L k y) :
    Columns C.mem (C.check B d) (C.check B A) := by
  obtain ⟨G,g⟩ := C.filterGraph B
  refine ⟨G,C.check B j,?_,?_⟩
  · intro i x y e f
    obtain ⟨p,hp,k,a,⟨z,m,o⟩,eq,rfl⟩ := (g _ _).mp e
    obtain ⟨q,hq,l,b,⟨w,n,u⟩,eq',rfl⟩ := (g _ _).mp f
    obtain rfl := C.checkInject B k l (eq.trans eq'.symm)
    obtain ⟨s,_,sp,sq⟩ := C.gen.directed hp hq
    exact congrArg (C.check B) (((h.carrier _).mp s.property).one k a b
      ⟨z,(h.order s p).mp sp z m,o⟩ ⟨w,(h.order s q).mp sq w n,u⟩)
  intro y my
  obtain ⟨x,mx,rfl⟩ := (C.checkTrace B A y).mp my
  obtain ⟨i,mi,p,hp,k,o,e⟩ := h.column B.toSets reg keys mj (allowed x mx) C.gen
  exact ⟨_,((C.initial B).edge _ _).mp mi,_,(C.initial B).pair_up o,
    (g _ _).mpr ⟨p,hp,k,x,e,rfl,rfl⟩⟩

#print axioms collapsedColumn
end LTF.CHOICE.Poset.Context
