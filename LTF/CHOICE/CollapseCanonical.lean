import LTF.CHOICE.CollapseCanonicalCode
import LTF.CHOICE.CollapseOrdinalValue

/-! Collection bounds the possible decided ordinals and then the
names of their members. No antichain or choice of a name below
every condition is needed. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {b g γ n m p d x z : X} {i j k l u : Nat}

theorem canonicalExists (P : Poset r) (B : Base r) (rich : Lift.Rich r) (γ : X) :
    ∃ n, Canonical r P.base P.graph γ n := by
  obtain ⟨U,h⟩ := B.collect _ (decisionFormula r P.base P.graph γ) P.base
  obtain ⟨V,l⟩ := B.union U
  obtain ⟨A,k⟩ := B.collect (fun x y => P.checkName B x = y) (P.checkDef B) V
  obtain ⟨T,t,m,cl⟩ := B.rows.common A P.base
  obtain ⟨D,cover⟩ := B.rows.box T
  obtain ⟨n,e⟩ := B.sep _ (entryPure r P.base P.graph γ) D
  refine ⟨n,?_⟩
  intro z
  apply (e z).trans
  refine ⟨And.right,fun q => ⟨?_,q⟩⟩
  obtain ⟨p,d,x,y,mp,j,mx,v,o⟩ := q
  obtain ⟨a,ma,u⟩ := h p mp ⟨d,j⟩
  have md : r d U := singleDecision P B rich mp u j ▸ ma
  obtain ⟨w,mw,g⟩ := k x ((l x).mpr ⟨d,md,mx⟩) ⟨_,rfl⟩
  have eq : w = y := g.symm.trans ((checkIff P B _ _).mp v)
  obtain ⟨b,mb,f⟩ := cover y p (cl _ t _ (eq ▸ mw)) (cl _ m _ mp)
  exact B.toSets.pairEq f o ▸ mb

theorem Canonical.eval (h : Canonical r P.base P.graph γ n) (B : Base r) (C : P.Context H)
    (existsSucc : ∃ d, Collapse.Successor C.mem (C.check B γ) d) :
    Collapse.Successor C.mem (C.check B γ) (C.eval n) := by
  obtain ⟨u,t⟩ := existsSucc
  obtain ⟨d,ord,rfl⟩ := C.checkedOrdinal B t.limit.1
  obtain ⟨q,m,e⟩ := decides B C ord t
  have same : C.eval n = C.check B d := by
    apply C.extensional
    intro z
    rw [C.entries,C.checkTrace]
    constructor
    · rintro ⟨y,p,hp,l,rfl⟩
      obtain ⟨c,x,v,mx,rfl⟩ := (h.read B p y).mp l
      have eq := C.checkInject B c d ((DecidesSuccessor.sound B C hp v).unique (C.base B) t)
      exact ⟨x,eq ▸ mx,rfl⟩
    rintro ⟨x,mx,rfl⟩
    exact ⟨_,q,m,(h.read B q _).mpr ⟨d,x,e,mx,rfl⟩,rfl⟩
  rwa [same]

#print axioms canonicalExists
#print axioms Canonical.eval
end LTF.CHOICE.Syntax
