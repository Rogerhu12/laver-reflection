import LTF.CHOICE.Scope
import LTF.CHOICE.Foundation

/-! Collection passes to the generic quotient. We collect names over
pairs of an input name and a condition. This requires no choice of
a witness uniformly across the generic filter. -/
namespace LTF.CHOICE
open G Poset
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}

def Collect (r : X → X → Prop) :=
  ∀ R, Binary r R → ∀ a, ∃ b, ∀ x, r x a → (∃ y, R x y) → ∃ y, r y b ∧ R x y

structure Base (r : X → X → Prop) : Prop extends Collapse.Sets r where
  collect : Collect r

namespace Poset.Context
variable (C : P.Context H)

theorem binary {D : C.Universe → C.Universe → Prop} (d : Binary C.mem D) :
    ∃ R : X → X → X → Prop, Formula₃ r R ∧
    ∀ x y, D (C.eval x) (C.eval y) ↔ ∃ p : P.Cond, H p ∧ R x y p.val := by
  have b : TypedPure C.mem id (fun z : C.Universe × C.Universe => D z.2 z.1) :=
    d (.wk .root) .top
  obtain ⟨T,v,_,k⟩ := truth C b (C.more _ _ C.one)
  refine ⟨fun x y p => T (y,x) p,?_,fun x y => k (y,x)⟩
  intro Δ instScope x y p hx hy hp
  exact v (f := fun e => (y e,x e)) ⟨hy,hx⟩ hp

private def Mix (r : X → X → Prop) (R : X → X → X → Prop) (i y : X) :=
  ∃ x p, OP r x p i ∧ R x y p

private theorem mixDef {R : X → X → X → Prop} (d : Formula₃ r R) :
    Binary r (Mix r R) := by
  intro Γ instScope i y hi hy
  unfold Mix
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk .top) .top (.wk (.wk hi)))
    (d (.wk .top) (.wk (.wk hy)) .top)

theorem collection (f : Collect r) : Collect C.mem := by
  intro D d A
  obtain ⟨a,rfl⟩ := C.rep A
  obtain ⟨t,ha,hp,cl⟩ := C.rows.common a P.base
  obtain ⟨box,b⟩ := C.rows.box t
  obtain ⟨R,v,k⟩ := C.binary d
  obtain ⟨u,m⟩ := f _ (mixDef v) box
  obtain ⟨z,j⟩ := C.envelope u
  refine ⟨z,?_⟩
  rintro w h ⟨q,e⟩
  obtain ⟨x,_,_,s,rfl⟩ := (C.entries w a).mp h
  obtain ⟨y,rfl⟩ := C.rep q
  obtain ⟨p,g,i⟩ := (k x y).mp e
  obtain ⟨pair,l,o⟩ := b _ _ (closedSubname cl ha s) (cl _ hp _ p.property)
  obtain ⟨n,mn,x',p',op,t'⟩ := m pair l ⟨y,x,p.val,o,i⟩
  obtain ⟨rfl,rfl⟩ := op_unique op o
  exact ⟨C.eval n,(j _).mpr ⟨n,mn,rfl⟩,(k _ _).mpr ⟨p,g,t'⟩⟩

theorem base (s : Base r) : Base C.mem :=
  ⟨sets C s.toSets,C.collection s.collect⟩

#print axioms base
end Poset.Context
end LTF.CHOICE
