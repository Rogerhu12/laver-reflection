import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRecovery
import LTF.CHOICE.CollapseKeys
import LTF.CHOICE.LiftRelation

/-! A set in the extension evaluates the second components of all
ground pairs in a fixed box.  This is not a global valuation map. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {U V : X}

theorem nameTable (prod : Collapse.Product r P.base U V) {E : C.Universe}
    (env : ∀ y, C.mem y E ↔ C.Inside U y) :
    ∃ G, MapsTo C.mem G (C.check B V) E ∧
      ∀ z q x, r z V → OP r q x z → Reads C.mem G (C.check B z) (C.eval x) := by
  let R := fun (_ a x : X) => ∃ z q, r z V ∧ OP r q x z ∧ P.checkName B z = a
  have dp : Formula₃ r R := by
    intro Γ instScope p a x _ ha hx
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param V))
      (.both (TypedPure.op .top (.wk (.wk hx)) (.wk .top))
        (P.checkDef B (.wk .top) (.wk (.wk ha))))
  obtain ⟨b,cover⟩ := B.collect (fun x y => P.checkName B x = y) (P.checkDef B) V
  obtain ⟨t,mb,mu,cl⟩ := B.rows.common b U
  have low : ∀ p a x, R p a x → r a t ∧ r x t := by
    rintro _ a x ⟨z,q,m,o,rfl⟩
    obtain ⟨w,mw,rfl⟩ := cover z m ⟨_,rfl⟩
    exact ⟨cl _ mb _ mw,cl _ mu _ (prod.coords m o).2⟩
  obtain ⟨e,read⟩ := Lift.relationName C B.toSets (R := R) dp t low
  have row : ∀ z q x, r z V → OP r q x z → Reads C.mem e (C.check B z) (C.eval x) := by
    intro z q x m o
    obtain ⟨p,hp⟩ := C.gen.inhabited
    exact (read _ _).mpr ⟨p,hp,_,x,⟨z,q,m,o,rfl⟩,rfl,rfl⟩
  have total : ∀ i, C.mem i (C.check B V) → ∃ y, C.mem y E ∧ Reads C.mem e i y := by
    intro i mi
    obtain ⟨z,m,rfl⟩ := (C.checkTrace B V i).mp mi
    obtain ⟨q,x,_,mx,o⟩ := (prod z).mp m
    exact ⟨_,(env _).mpr ⟨x,mx,rfl⟩,row z q x m o⟩
  have unique : ∀ i, C.mem i (C.check B V) → ∀ x y, C.mem x E → C.mem y E →
      Reads C.mem e i x → Reads C.mem e i y → x = y := by
    intro i _ x y _ _ ex ey
    obtain ⟨_,_,_,u,⟨z,q,_,o,rfl⟩,eq,rfl⟩ := (read _ _).mp ex
    obtain ⟨_,_,_,v,⟨z',q',_,o',rfl⟩,eq',rfl⟩ := (read _ _).mp ey
    obtain rfl := C.checkInject B z z' (eq.trans eq'.symm)
    exact congrArg C.eval (op_unique o o').2
  obtain ⟨G,m,h⟩ := (LTF.CHOICE.Poset.sets C B.toSets).collect
    (Collapse.readFormula C.mem e) total unique
  refine ⟨G,m,?_⟩
  intro z q x mz o
  exact (h _ _).mpr ⟨((C.initial B).edge _ _).mp mz,
    (env _).mpr ⟨x,(prod.coords mz o).2,rfl⟩,row z q x mz o⟩

#print axioms nameTable
end LTF.CHOICE.Poset.Context
