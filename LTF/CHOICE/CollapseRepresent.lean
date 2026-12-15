import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseFilter
import LTF.CHOICE.LiftRelation

/-! A column covering a ground set of names also covers their
values.  No choice of representatives for an entire range is used. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K A T : X}

theorem Columns.injects (h : Columns r d K) (S : Sets r) (ord : Ordinal r d) :
    ∃ f, Injects r f K d := by
  obtain ⟨G,j,one,hit⟩ := h
  have dp : Formula r (Appears r G j) := by
    intro Γ instScope i y hi hy
    unfold Appears
    apply TypedPure.ex
    exact .both (TypedPure.op (.wk hi) (.param j) .top) (TypedPure.reads (.param G) .top (.wk hy))
  refine firstAppearance S ord dp ?_ hit
  rintro i x y ⟨k,o,e⟩ ⟨l,o',e'⟩
  rw [S.pairEq o' o] at e'
  exact one k x y e e'

theorem Columns.project (h : Columns r d K) (S : Sets r) (det : Compatible r T T)
    (onto : ∀ y, r y A → ∃ a, r a K ∧ Reads r T a y) : Columns r d A := by
  obtain ⟨G,j,one,hit⟩ := h
  obtain ⟨b,c,cl⟩ := S.rows.cover G
  obtain ⟨f,_,read⟩ := S.pack (compositionFormula r G T) b A
  refine ⟨f,j,?_,?_⟩
  · intro k x y e e'
    obtain ⟨_,_,a,p,q⟩ := (read _ _).mp e
    obtain ⟨_,_,a',p',q'⟩ := (read _ _).mp e'
    rw [one k a' a p' p] at q'
    exact det a x y q q'
  intro y my
  obtain ⟨a,ma,e⟩ := onto y my
  obtain ⟨i,mi,k,o,u⟩ := hit a ma
  have mk : r k b := by
    obtain ⟨p,m,l,_,v,_,pair⟩ := u
    exact cl _ (cl _ (cl _ c _ m) _ ((pair l).mpr (.inl rfl))) _ ((v k).mpr (.inl rfl))
  exact ⟨i,mi,k,o,(read k y).mpr ⟨mk,my,a,u,e⟩⟩

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {U : X} {d A : C.Universe}

theorem nameValues (U : X) :
    ∃ T, ∀ i y, Reads C.mem T i y ↔
      ∃ a, r a U ∧ C.check B a = i ∧ C.eval a = y := by
  obtain ⟨b,cover⟩ := B.collect (fun x y => P.checkName B x = y) (P.checkDef B) U
  obtain ⟨t,mb,mu,cl⟩ := B.rows.common b U
  let R := fun (_ i y : X) => r y U ∧ P.checkName B y = i
  have dp : Formula₃ r R := by
    intro Γ instScope p i y _ hi hy
    exact .both (.mem hy (.param U)) (P.checkDef B hy hi)
  have low : ∀ p i y, R p i y → r i t ∧ r y t := by
    rintro _ i y ⟨my,rfl⟩
    obtain ⟨a,ma,rfl⟩ := cover y my ⟨_,rfl⟩
    exact ⟨cl _ mb _ ma,cl _ mu _ my⟩
  obtain ⟨T,read⟩ := Lift.relationName C B.toSets (R := R) dp t low
  refine ⟨T,?_⟩
  intro i y
  apply (read _ _).trans
  constructor
  · rintro ⟨_,_,_,a,⟨ma,rfl⟩,eq,e⟩
    exact ⟨a,ma,eq,e⟩
  rintro ⟨a,ma,eq,e⟩
  obtain ⟨p,hp⟩ := C.gen.inhabited
  exact ⟨p,hp,_,a,⟨ma,rfl⟩,eq,e⟩

theorem namedColumn (col : Columns C.mem d (C.check B U))
    (bound : ∀ y, C.mem y A → C.Inside U y) : Columns C.mem d A := by
  obtain ⟨T,q⟩ := C.nameValues B U
  apply col.project (LTF.CHOICE.Poset.sets C B.toSets) (T := T)
  · intro i x y e e'
    obtain ⟨a,_,eq,rfl⟩ := (q _ _).mp e
    obtain ⟨b,_,eq',rfl⟩ := (q _ _).mp e'
    exact congrArg C.eval (C.checkInject B a b (eq.trans eq'.symm))
  intro y my
  obtain ⟨a,ma,rfl⟩ := bound y my
  exact ⟨_,((C.initial B).edge _ _).mp ma,(q _ _).mpr ⟨a,ma,rfl,rfl⟩⟩

#print axioms namedColumn
end LTF.CHOICE.Poset.Context
